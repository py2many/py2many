#!/usr/bin/env bash

# Type-check/run a single generated .lean file through Lake.
#
# Lean's verification flow: if the file type-checks, its pre/post-conditions and
# invariants (#805) hold -- the equivalent of
# `py2many --smt file.py | z3 -smt2 -in` reporting no counter-example.
#
# `lean` and `lake` come from the `http:lean` mise tool (MISE_ENV=lean), so this
# is expected to be invoked under `MISE_ENV=lean mise exec -- ...`; lake is found
# via the inherited PATH.
#
# Both tools locate their installation from their own executable path
# (IO.appDir.parent / /proc/self/exe), so they need a real glibc loader on
# Alpine -- plain gcompat's ld-linux shim is busybox, which makes that path
# read /bin/busybox and breaks lake ("could not detect the configuration of
# the Lake installation", or it runs "//bin/lean"). The lean CI image installs
# one for that reason; see the `should_install lean` branch in docker/Dockerfile.

if [ $# -eq 0 ]; then
    echo "Usage: $0 [mode] test_file.lean [args...]"
    echo "Modes: run (default, build then execute), build (verify only)"
    exit 1
fi

# Optional leading mode, then the .lean file, then any program arguments.
case "$1" in
    run | build)
        MODE=$1
        shift
        ;;
    *)
        MODE="run"
        ;;
esac
TEST_FILE=$1
shift
PROG_ARGS=("$@")

# Make the test file absolute before we cd away from the caller's directory.
TEST_FILE="$(cd "$(dirname "$TEST_FILE")" && pwd)/$(basename "$TEST_FILE")"

# Build in a private per-invocation lake project so concurrent runs
# (pytest-xdist) don't clobber a shared Main.lean or .lake build output.
WORK="$(mktemp -d "${TMPDIR:-/tmp}/lean-runner.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT
cat > "$WORK/lakefile.toml" <<'EOF'
name = "verify"
defaultTargets = ["verify"]

[[lean_exe]]
name = "verify"
root = "Main"
EOF
cp "$TEST_FILE" "$WORK/Main.lean"
cd "$WORK"

# Build noise goes to stderr so stdout carries only the program's own output.
# "build" mode is verify-only: type-check the module without linking an
# executable, since proof-only modules need not define `main` (an executable
# target would fail with `undefined symbol: main`).
if [ "$MODE" = "build" ]; then
    if ! lake env lean Main.lean 1>&2; then
        echo "Build failed" >&2
        exit 1
    fi
    exit 0
fi

# "run" mode builds an executable and executes it directly so its exit code
# isn't conflated with lake's.
if ! lake build 1>&2; then
    echo "Build failed" >&2
    exit 1
fi
./.lake/build/bin/verify "${PROG_ARGS[@]}"
