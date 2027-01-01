# syntax=docker/dockerfile:1
#
# .github/workflows/main.yml builds and pushes this image before running tests.
#
# The image intentionally contains the language runtimes and test helpers that
# used to be assembled by GitHub Actions setup actions in main.yml.
FROM alpine:3.20

ARG FOCUS=
ARG V_VERSION=0.5.3
ARG RUST_TOOLCHAIN=stable
ARG DART_VERSION=3.4.4
ARG FLUTTER_VERSION=3.22.3
ARG GO_VERSION=1.26.0
ARG JULIA_VERSION=1.10.5
ARG KOTLIN_VERSION=1.7.20
ARG ZIG_VERSION=0.14.0

ENV HOME=/root \
    PATH="/root/.venv/bin:/root/go/bin:/usr/local/go/bin:/root/.cargo/bin:/root/.pub-cache/bin:/opt/v:/opt/flutter/bin:/opt/dart-sdk/bin:/opt/julia/bin:/opt/kotlinc/bin:/opt/zig:${PATH}" \
    CXX=clang++ \
    CXXFLAGS="-fuse-ld=lld" \
    CLANG_FORMAT_STYLE=Google \
    KOTLIN_HOME=/opt/kotlinc \
    PUB_CACHE=/root/.pub-cache \
    VFLAGS="-cc gcc -gc none"

RUN apk add --no-cache \
      astyle \
      bash \
      build-base \
      ca-certificates \
      catch2 \
      clang \
      clang-extra-tools \
      cmake \
      curl \
      dub \
      gc-dev \
      git \
      gcompat \
      libc++ \
      libc++-dev \
      libstdc++ \
      linux-headers \
      lld \
      ldc \
      make \
      maven \
      nim \
      openjdk17-jdk \
      python3 \
      python3-dev \
      py3-pip \
      py3-virtualenv \
      sudo \
      tar \
      unzip \
      xz \
      z3 \
      z3-dev \
      zip \
      zstd

SHELL ["/bin/bash", "-o", "pipefail", "-c"]

RUN should_install() { case "${FOCUS}" in ""|all|omni|"${1}") return 0 ;; *) return 1 ;; esac; }; \
    echo "Building py2many CI image for focus: ${FOCUS:-all}"

RUN should_install() { case "${FOCUS}" in ""|all|omni|"${1}") return 0 ;; *) return 1 ;; esac; }; \
    if should_install go; then \
      arch="$(apk --print-arch)" \
      && case "${arch}" in \
        x86_64) go_arch="amd64" ;; \
        aarch64) go_arch="arm64" ;; \
        *) echo "Unsupported Go release target: ${arch}" >&2; exit 1 ;; \
      esac \
      && curl -fsSL -o /tmp/go.tar.gz "https://go.dev/dl/go${GO_VERSION}.linux-${go_arch}.tar.gz" \
      && rm -rf /usr/local/go \
      && tar -C /usr/local -xzf /tmp/go.tar.gz \
      && rm /tmp/go.tar.gz \
      && go version; \
    fi

RUN python3 -m venv "${HOME}/.venv" \
    && source "${HOME}/.venv/bin/activate" \
    && pip install --upgrade pip \
    && pip install \
      black==24.10.0 \
      conan \
      cpplint \
      flake8 \
      isort==5.13.2 \
      jgo \
      setuptools \
      tox

RUN should_install() { case "${FOCUS}" in ""|all|omni|"${1}") return 0 ;; *) return 1 ;; esac; }; \
    if should_install rust; then \
      curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs \
        | sh -s -- -y --default-toolchain "${RUST_TOOLCHAIN}" --component clippy,rustfmt; \
    fi

# Lean 4 is a glibc toolchain, and both `lean` and `lake` locate their
# installation from their own executable path (IO.appDir / /proc/self/exe).
# Under plain gcompat that path resolves to /bin/busybox -- gcompat's
# ld-linux shim *is* busybox -- so Lean's sysroot comes out as "/" and the
# stdlib search path becomes "//lib/lean"; lake then reports "could not detect
# the configuration of the Lake installation" or runs "//bin/lean". Install a
# real glibc loader (same package mojo uses below) so self-detection works and
# `lake build` behaves like it does on any glibc distro. V 0.5.3 also needs
# GLIBC_2.34 symbols (e.g. pthread_rwlockattr_setkind_np), which Alpine 3.20's
# gcompat does not provide, so install the same loader for vlang before it runs.
ARG GLIBC_VER=2.35-r1
RUN should_install() { case "${FOCUS}" in ""|all|omni|"${1}") return 0 ;; *) return 1 ;; esac; }; \
    if should_install lean || should_install vlang; then \
      curl -fsSL -o "/tmp/glibc-${GLIBC_VER}.apk" "https://github.com/sgerrand/alpine-pkg-glibc/releases/download/${GLIBC_VER}/glibc-${GLIBC_VER}.apk" \
      && curl -fsSL -o "/tmp/glibc-bin-${GLIBC_VER}.apk" "https://github.com/sgerrand/alpine-pkg-glibc/releases/download/${GLIBC_VER}/glibc-bin-${GLIBC_VER}.apk" \
      && apk add --no-cache --allow-untrusted --force-overwrite "/tmp/glibc-${GLIBC_VER}.apk" "/tmp/glibc-bin-${GLIBC_VER}.apk" \
      && rm -f /tmp/glibc-*.apk \
      && /lib/ld-linux-x86-64.so.2 --version | head -n 1; \
    fi

RUN should_install() { case "${FOCUS}" in ""|all|omni|"${1}") return 0 ;; *) return 1 ;; esac; }; \
    if should_install vlang; then \
      curl -fsSL -o /tmp/v.zip "https://github.com/vlang/v/releases/download/${V_VERSION}/v_linux.zip" \
      && unzip -q /tmp/v.zip -d /opt \
      && rm /tmp/v.zip \
      && ln -sf /opt/v/v /usr/local/bin/v \
      && v version; \
    fi

RUN should_install() { case "${FOCUS}" in ""|all|omni|"${1}") return 0 ;; *) return 1 ;; esac; }; \
    if should_install julia; then \
      curl -fsSL -o /tmp/julia.tar.gz \
        "https://julialang-s3.julialang.org/bin/linux/x64/${JULIA_VERSION%.*}/julia-${JULIA_VERSION}-linux-x86_64.tar.gz" \
      && mkdir -p /opt/julia \
      && tar -xzf /tmp/julia.tar.gz -C /opt/julia --strip-components=1 \
      && rm /tmp/julia.tar.gz \
      && ln -sf /usr/lib/libgcc_s.so.1 /opt/julia/lib/julia/libgcc_s.so.1 \
      && julia --version; \
    fi

RUN should_install() { case "${FOCUS}" in ""|all|omni|"${1}") return 0 ;; *) return 1 ;; esac; }; \
    if should_install kotlin; then \
      curl -fsSL -o /tmp/kotlin.zip \
        "https://github.com/JetBrains/kotlin/releases/download/v${KOTLIN_VERSION}/kotlin-compiler-${KOTLIN_VERSION}.zip" \
      && unzip -q /tmp/kotlin.zip -d /opt \
      && rm /tmp/kotlin.zip \
      && kotlin -version; \
    fi

RUN should_install() { case "${FOCUS}" in ""|all|omni|"${1}") return 0 ;; *) return 1 ;; esac; }; \
    if should_install dart; then \
      curl -fsSL -o /tmp/dart.zip \
        "https://storage.googleapis.com/dart-archive/channels/stable/release/${DART_VERSION}/sdk/dartsdk-linux-x64-release.zip" \
      && unzip -q /tmp/dart.zip -d /opt \
      && rm /tmp/dart.zip; \
    fi

RUN should_install() { case "${FOCUS}" in ""|all|omni|"${1}") return 0 ;; *) return 1 ;; esac; }; \
    if should_install dart; then \
      curl -fsSL -o /tmp/flutter.tar.xz \
        "https://storage.googleapis.com/flutter_infra_release/releases/stable/linux/flutter_linux_${FLUTTER_VERSION}-stable.tar.xz" \
      && tar -xJf /tmp/flutter.tar.xz -C /opt \
      && rm /tmp/flutter.tar.xz \
      && git config --global --add safe.directory /opt/flutter \
      && flutter config --no-analytics \
      && flutter --version; \
    fi

ENV MODULAR_HOME=${HOME}/life/.pixi/envs/default/share/max
COPY docker/mojo-alpine/pixi.toml docker/mojo-alpine/pixi.lock ${HOME}/life/
RUN should_install() { case "${FOCUS}" in ""|all|omni|"${1}") return 0 ;; *) return 1 ;; esac; }; \
    if should_install mojo; then \
      curl -fsSL https://pixi.sh/install.sh | bash \
      && ln -sf "${HOME}/.pixi/bin/pixi" /usr/local/bin/pixi \
      && GLIBC_VER=2.35-r1 \
      && curl -fsSL -o "/tmp/glibc-${GLIBC_VER}.apk" "https://github.com/sgerrand/alpine-pkg-glibc/releases/download/${GLIBC_VER}/glibc-${GLIBC_VER}.apk" \
      && curl -fsSL -o "/tmp/glibc-bin-${GLIBC_VER}.apk" "https://github.com/sgerrand/alpine-pkg-glibc/releases/download/${GLIBC_VER}/glibc-bin-${GLIBC_VER}.apk" \
      && apk add --no-cache --allow-untrusted --force-overwrite "/tmp/glibc-${GLIBC_VER}.apk" "/tmp/glibc-bin-${GLIBC_VER}.apk" \
      && rm -f /tmp/glibc-*.apk \
      && cd "${HOME}/life" \
      && CONDA_OVERRIDE_GLIBC=2.35 pixi install --frozen \
      && ln -sf "${HOME}/life/.pixi/envs/default/bin/mblack" /usr/local/bin/mblack \
      && mkdir -p /opt/mojo-toolchain \
      && ln -sf "${HOME}/life/.pixi/envs/default/bin/x86_64-conda-linux-gnu-gcc" /opt/mojo-toolchain/cc \
      && ln -sf "${HOME}/life/.pixi/envs/default/bin/x86_64-conda-linux-gnu-gcc" /opt/mojo-toolchain/gcc \
      && ln -sf "${HOME}/life/.pixi/envs/default/bin/x86_64-conda-linux-gnu-g++" /opt/mojo-toolchain/c++ \
      && ln -sf "${HOME}/life/.pixi/envs/default/bin/x86_64-conda-linux-gnu-g++" /opt/mojo-toolchain/g++ \
      && printf '#!/bin/sh\nexport PATH=/opt/mojo-toolchain:$PATH\nexec %s/life/.pixi/envs/default/bin/mojo "$@"\n' "${HOME}" > /usr/local/bin/mojo \
      && chmod +x /usr/local/bin/mojo \
      && mojo --version \
      && printf 'def main():\n    print("mojo build works on alpine")\n' > /tmp/t.mojo \
      && mojo build /tmp/t.mojo -o /tmp/t.out && /tmp/t.out \
      && mojo format /tmp/t.mojo \
      && rm -f /tmp/t.mojo /tmp/t.out; \
    fi

RUN should_install() { case "${FOCUS}" in ""|all|omni|"${1}") return 0 ;; *) return 1 ;; esac; }; \
    if should_install julia; then \
      julia -e 'using Pkg; Pkg.add("JuliaFormatter"); Pkg.add("SuperEnum")' \
      && JULIA_FORMATTER_ROOT="$(julia -e 'import JuliaFormatter;print(dirname(dirname(pathof(JuliaFormatter))));')" \
      && ln -sf "${JULIA_FORMATTER_ROOT}/bin/format.jl" /usr/local/bin/format.jl; \
    fi

COPY scripts /scripts

RUN should_install() { case "${FOCUS}" in ""|all|omni|"${1}") return 0 ;; *) return 1 ;; esac; }; \
    if should_install cpp; then \
      source "${HOME}/.venv/bin/activate" \
      && mkdir -p /work/tests \
      && cd /work \
      && /scripts/cpp-setup.sh; \
    fi

RUN should_install() { case "${FOCUS}" in ""|all|omni|"${1}") return 0 ;; *) return 1 ;; esac; }; \
    if should_install dart; then \
      mkdir -p /work/tests \
      && cd /work \
      && /scripts/dart-setup.sh; \
    fi

RUN should_install() { case "${FOCUS}" in ""|all|omni|"${1}") return 0 ;; *) return 1 ;; esac; }; \
    if should_install dlang; then \
      /scripts/dlang-setup.sh; \
    fi

RUN should_install() { case "${FOCUS}" in ""|all|omni|"${1}") return 0 ;; *) return 1 ;; esac; }; \
    if should_install go; then \
      mkdir -p /work/tests \
      && cd /work \
      && /scripts/go-setup.sh; \
    fi

RUN should_install() { case "${FOCUS}" in ""|all|omni|"${1}") return 0 ;; *) return 1 ;; esac; }; \
    if should_install zig; then \
      arch="$(apk --print-arch)" \
      && curl -fsSL -o /tmp/zig.tar.xz \
        "https://ziglang.org/download/${ZIG_VERSION}/zig-linux-${arch}-${ZIG_VERSION}.tar.xz" \
      && mkdir -p /opt/zig \
      && tar -xJf /tmp/zig.tar.xz -C /opt/zig --strip-components=1 \
      && rm /tmp/zig.tar.xz \
      && zig version \
      && mkdir -p /work/tests \
      && cd /work \
      && /scripts/zig-setup.sh; \
    fi

RUN should_install() { case "${FOCUS}" in ""|all|omni|"${1}") return 0 ;; *) return 1 ;; esac; }; \
    if should_install vlang; then \
      /scripts/vlang-setup.sh; \
    fi

COPY docker/entrypoint.sh /entrypoint.sh

ENTRYPOINT ["/entrypoint.sh"]
