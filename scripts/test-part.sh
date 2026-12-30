#!/usr/bin/env bash
# Runs one part of `cargo test`, so that CI can run the parts side by side.
# `rest` takes every test file that no other part names, so a new one is never left out.
set -euo pipefail
root=$(git -C "$(dirname -- "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)
long=(claims soundness audit)
cli=(cli)
saved=(saved)
# Each test has a target directory of its own, and may share what is named by its content.
export DANGER_SHARED_DIR=${DANGER_SHARED_DIR:-$root/target/shared}
cargo_test() { cargo test --manifest-path "$root/Cargo.toml" "$@"; }
prover_half=(
    formal::control::tests::a_
)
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
    prover-a) cargo_test -p dangerc --bins -- "${prover_half[@]}" ;;
    prover-b) cargo_test -p dangerc --bins -- formal::control "${prover_half[@]/#/--skip=}" ;;
    soundness) cargo_test -p dangerc --bins -- formal::soundness ;;
    soundness-a) cargo_test -p dangerc --bins -- "${soundness_half[@]}" ;;
    soundness-b) cargo_test -p dangerc --bins -- formal::soundness "${soundness_half[@]/#/--skip=}" ;;
    units) cargo_test -p dangerc --bins -- --skip formal::control --skip formal::soundness ;;
    long) cargo_test -p dangerc "${long[@]/#/--test=}" ;;
    cli) cargo_test -p dangerc "${cli[@]/#/--test=}" ;;
    saved) cargo_test -p dangerc "${saved[@]/#/--test=}" ;;
    saved-unit) cargo_test -p dangerc "${saved[@]/#/--test=}" -- --skip=the_proofs_beside_the_examples_are_current ;;
    saved-examples) cargo_test -p dangerc "${saved[@]/#/--test=}" -- the_proofs_beside_the_examples_are_current ;;
    saved-examples-a) DANGER_SAVED_EXAMPLES_SHARD=0/2 cargo_test -p dangerc "${saved[@]/#/--test=}" -- the_proofs_beside_the_examples_are_current ;;
    saved-examples-b) DANGER_SAVED_EXAMPLES_SHARD=1/2 cargo_test -p dangerc "${saved[@]/#/--test=}" -- the_proofs_beside_the_examples_are_current ;;
    rest | rest-a | rest-b)
        tests=()
        for file in "$root"/crates/dangerc/tests/*.rs; do
            name=$(basename "$file" .rs)
            [[ " ${long[*]} ${cli[*]} ${saved[*]} " == *" $name "* ]] && continue
            case $1 in
                rest-a) [[ $name == [a-l]* ]] || continue ;;
                rest-b) [[ $name != [a-l]* ]] || continue ;;
            esac
            tests+=("--test=$name")
        done
        code=0
        cargo_test -p dangerc --no-fail-fast "${tests[@]}" || code=$?
        if [[ $1 != rest-a ]]; then
            cargo_test --workspace --exclude dangerc || code=$?
        fi
        exit "$code"
        ;;
    *) echo "usage: scripts/test-part.sh prover|prover-a|prover-b|soundness|soundness-a|soundness-b|units|long|cli|saved|saved-unit|saved-examples|saved-examples-a|saved-examples-b|rest|rest-a|rest-b" >&2; exit 2 ;;
esac
