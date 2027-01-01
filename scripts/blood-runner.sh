#!/usr/bin/env bash

# Compile and/or run a single generated .blood file via `blood build`.
#
# Building inside a private per-invocation Blood package directory gives the
# compiled binary the exact case name (so argv[0] matches e.g. `sys_argv`) and
# keeps concurrent pytest runs isolated from one another.

set -euo pipefail

if [ $# -eq 0 ]; then
    echo "Usage: $0 [compile|run] test_file.blood [args...]" >&2
    exit 1
fi

case "$1" in
    compile | run)
        MODE="$1"
        shift
        ;;
    *)
        MODE="run"
        ;;
esac

TEST_FILE="$1"
shift
PROG_ARGS=("$@")

BIN_NAME="$(basename -s .blood "$TEST_FILE")"
TEST_FILE="$(cd "$(dirname "$TEST_FILE")" && pwd)/$(basename "$TEST_FILE")"

WORK="$(mktemp -d "${TMPDIR:-/tmp}/blood-runner.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

cat > "$WORK/package.blood" <<'EOF'
Package {
    name: "app"
    entry: "main.main"
}
EOF
mkdir -p "$WORK/src"
cp "$TEST_FILE" "$WORK/src/main.blood"

# Compiler output goes to stderr so stdout carries only the program's output.
# Run `blood check` first so every definition in the module (even helpers not
# reachable from `main`) is typechecked, then build the executable.
if ! (cd "$WORK" && blood check && blood build main.main -o "$WORK/$BIN_NAME") 1>&2; then
    echo "Build failed" >&2
    exit 1
fi

if [ "$MODE" = "run" ]; then
    "$WORK/$BIN_NAME" "${PROG_ARGS[@]}"
fi
