#!/usr/bin/env bash
# Runs one part of `cargo test`, so that CI can run the parts side by side.
# `rest` takes every test file that no other part names, so a new one is never left out.
set -euo pipefail
root=$(git -C "$(dirname -- "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)
long=(claims soundness audit)
# Each test has a target directory of its own, and may share what is named by its content.
export DANGER_SHARED_DIR=${DANGER_SHARED_DIR:-$root/target/shared}
cargo_test() { cargo test --manifest-path "$root/Cargo.toml" "$@"; }
case ${1:-} in
    prover) cargo_test -p dangerc --bins -- formal::control ;;
    soundness) cargo_test -p dangerc --bins -- formal::soundness ;;
    units) cargo_test -p dangerc --bins -- --skip formal::control --skip formal::soundness ;;
    long) cargo_test -p dangerc "${long[@]/#/--test=}" ;;
    rest)
        tests=()
        for file in "$root"/crates/dangerc/tests/*.rs; do
            name=$(basename "$file" .rs)
            [[ " ${long[*]} " == *" $name "* ]] || tests+=("--test=$name")
        done
        code=0
        cargo_test -p dangerc --no-fail-fast "${tests[@]}" || code=$?
        cargo_test --workspace --exclude dangerc || code=$?
        exit "$code"
        ;;
    *) echo "usage: scripts/test-part.sh prover|soundness|units|long|rest" >&2; exit 2 ;;
esac
