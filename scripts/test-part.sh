#!/usr/bin/env bash
# Runs one part of `cargo test`, so that CI can run the parts side by side.
# `rest` takes every test file that no other part names, so a new one is never left out.
set -euo pipefail
root=$(git -C "$(dirname -- "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)
long=(claims soundness audit)
saved=(saved)
# Each test has a target directory of its own, and may share what is named by its content.
export DANGER_SHARED_DIR=${DANGER_SHARED_DIR:-$root/target/shared}
cargo_test() { cargo test --manifest-path "$root/Cargo.toml" "$@"; }
soundness_half=(
    formal::soundness::builtin_claims_hold_beside_sets_and_messages
    formal::soundness::proofs_
    formal::soundness::searches_
    formal::soundness::sets_
    formal::soundness::settled_
    formal::soundness::scalar_
    formal::soundness::proved_
)
case ${1:-} in
    prover) cargo_test -p dangerc --bins -- formal::control ;;
    soundness) cargo_test -p dangerc --bins -- formal::soundness ;;
    soundness-a) cargo_test -p dangerc --bins -- "${soundness_half[@]}" ;;
    soundness-b) cargo_test -p dangerc --bins -- formal::soundness "${soundness_half[@]/#/--skip=}" ;;
    units) cargo_test -p dangerc --bins -- --skip formal::control --skip formal::soundness ;;
    long) cargo_test -p dangerc "${long[@]/#/--test=}" ;;
    saved) cargo_test -p dangerc "${saved[@]/#/--test=}" ;;
    rest)
        # Cargo runs its test programs one after another, and few of them keep every core busy.
        lanes=("" "" "")
        at=0
        for file in "$root"/crates/dangerc/tests/*.rs; do
            name=$(basename "$file" .rs)
            [[ " ${long[*]} ${saved[*]} " == *" $name "* ]] || lanes[at++ % ${#lanes[@]}]+=" --test=$name"
        done
        cargo_test --workspace --no-run
        out=$(mktemp -d)
        trap 'rm -f -- "$out"/*; rmdir -- "$out"' EXIT
        pids=()
        for k in "${!lanes[@]}"; do
            read -ra tests <<<"${lanes[k]}"
            cargo_test -p dangerc --no-fail-fast "${tests[@]}" >"$out/$k" 2>&1 &
            pids+=($!)
        done
        code=0
        cargo_test --workspace --exclude dangerc || code=$?
        for k in "${!pids[@]}"; do
            wait "${pids[k]}" || code=$?
            cat "$out/$k"
        done
        exit "$code"
        ;;
    *) echo "usage: scripts/test-part.sh prover|soundness|soundness-a|soundness-b|units|long|saved|rest" >&2; exit 2 ;;
esac
