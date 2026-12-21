#!/usr/bin/env bash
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
echo "All executed checks matched. Deferred and skipped expectations have no verdict."
