#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Cargo runs its compiler through this. It builds even build scripts for musl, since the toolchain has
# that library and its linker. The machine's own would need a C compiler.

[[ " $* " != *" --emit="* || " $* " == *" --target"* ]] || {
  case $(uname -m) in
    aarch64 | arm64) host_musl=aarch64-unknown-linux-musl ;;
    *) host_musl=x86_64-unknown-linux-musl ;;
  esac
  set -- "$@" --target "$host_musl"
}

# antt words its linker option for a C compiler.
exec "${@/#link-arg=-Wl,/link-arg=}" -Clinker=rust-lld
