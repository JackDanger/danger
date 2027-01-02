#!/usr/bin/env bash
# The lints of CI, with the Rust version that CI pins, which may be newer than the one you build with.
# It compiles every test too. Run it before each push.
set -euo pipefail
root=$(git -C "$(dirname -- "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)
version=$(sed -n 's/^  RUST_VERSION: *//p' "$root/.github/workflows/ci.yml")
[[ $version =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]] || { echo "lint.sh: ci.yml names no RUST_VERSION" >&2; exit 2; }
if ! cargo "+$version" clippy --version >/dev/null 2>&1; then
    rustup toolchain install "$version" --profile minimal --component clippy
fi
for manifest in Cargo.toml rattle/rattle/tools/mir-llvm/Cargo.toml; do
    cargo "+$version" clippy --manifest-path "$root/$manifest" --all-targets -- -D warnings
done
