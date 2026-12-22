#!/usr/bin/env bash
# Builds the Rust components of the combined Danger + Rattle + LLVM repository:
#   - `danger` CLI (`crates/dangerc`)
#   - `mir-llvm` MIR-to-LLVM IR compiler (`rattle/rattle/tools/mir-llvm`)
#   - optionally `antt` (`--with-antt`, `rattle/antt`)
set -euo pipefail

usage="usage: scripts/build-toolchain.sh [--with-antt] [--test]

Builds Danger's CLI and in-repo mir-llvm backend in release mode.
  --with-antt   also build the AnTT proof checker (rattle/antt)
  --test        run the Rust test suites for danger and mir-llvm"

with_antt=
run_tests=
while [ $# -gt 0 ]; do
  case $1 in
    --with-antt) with_antt=1; shift ;;
    --test) run_tests=1; shift ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) echo "$usage" >&2; exit 2 ;;
  esac
done

root=$(cd "$(dirname "$0")/.." && pwd)
mir_llvm="$root/rattle/rattle/tools/mir-llvm"

echo "build-toolchain: building danger CLI..." >&2
cargo build --release --manifest-path "$root/Cargo.toml"

if [ -f "$mir_llvm/Cargo.toml" ]; then
  echo "build-toolchain: building mir-llvm..." >&2
  cargo build --release --manifest-path "$mir_llvm/Cargo.toml"
fi

if [ -n "$with_antt" ] && [ -f "$root/rattle/antt/Cargo.toml" ]; then
  echo "build-toolchain: building antt..." >&2
  cargo build --release --manifest-path "$root/rattle/antt/Cargo.toml" --package antt
fi

if [ -n "$run_tests" ]; then
  echo "build-toolchain: running danger tests..." >&2
  cargo test --manifest-path "$root/Cargo.toml"
  if [ -f "$mir_llvm/Cargo.toml" ]; then
    echo "build-toolchain: running mir-llvm tests..." >&2
    cargo test --manifest-path "$mir_llvm/Cargo.toml"
  fi
fi

cat >&2 <<EOF

Toolchain binaries ready:
  danger:   $root/target/release/danger
  mir-llvm: $mir_llvm/target/release/mir-llvm
EOF

if [ -x "$root/rattle/rattle/build/rattle" ] || [ -x "$root/rattle/rattle/build/fast/rattle" ]; then
  echo "  rattle:   found in $root/rattle/rattle/build/" >&2
  echo "Run \`./danger doctor --backend llvm --probe\` to verify the full toolchain." >&2
elif [ "$(uname -s)" = Darwin ]; then
  echo "Next (Apple Silicon): point RATTLE and RATTLE_SOURCES at a xymoxy/rattle checkout, or set DANGER_BUILD_HOST for Linux builds." >&2
else
  echo "Next (Linux x86-64): bootstrap rattle from $root/rattle/rattle with \`./bootstrap.sh\` (or \`dev/fastloop.sh /path/to/seed\`)." >&2
fi
