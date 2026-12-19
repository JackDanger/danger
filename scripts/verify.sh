#!/usr/bin/env bash
# Checks every example's `expect` declarations with `danger test`, which runs each one in both
# atomicity modes (agreement between them is the prototype's empirical check of the reduction it
# relies on) and checks each spec that states properties of its own.
#
#   scripts/verify.sh            every expectation
#   scripts/verify.sh --quick    skips expectations marked #[slow] (the exhaustive Paxos pass)
set -uo pipefail
root="$(dirname "$(dirname "$(realpath "${BASH_SOURCE[0]}")")")"
quick=()
[[ "${1:-}" == "--quick" ]] && quick=(--quick)
failed=()
for example in "$root"/examples/*.dg; do
    if ! "$root/danger" test "$example" "${quick[@]}" -- --max-states 200000000 2> >(grep -v '^danger: ' >&2); then
        failed+=("$(basename "$example")")
    fi
done
if ((${#failed[@]} > 0)); then
    echo "expectations failed in: ${failed[*]}"
    exit 1
fi
echo "every expectation in every example holds in both atomicity modes"
