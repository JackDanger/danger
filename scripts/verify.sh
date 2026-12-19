#!/usr/bin/env bash
# Runs every example variant listed in examples/expected.txt in both atomicity modes and fails if
# any verdict differs from the expected one. Agreement between the default (coarse) mode and --fine
# is the prototype's empirical check of the Lipton reduction it relies on.
#
#   scripts/verify.sh            every variant, both modes
#   scripts/verify.sh --quick    skips the variants that explore more than a few million states
set -uo pipefail
root="$(dirname "$(dirname "$(realpath "${BASH_SOURCE[0]}")")")"
quick=false
[[ "${1:-}" == "--quick" ]] && quick=true
failures=0
while read -r file features expected; do
    [[ -z "$file" || "$file" == \#* ]] && continue
    if $quick && [[ "$file" == paxos.dg && "$expected" == PASS ]]; then
        continue
    fi
    flags=()
    if [[ "$features" != "-" ]]; then
        IFS=',' read -ra names <<< "$features"
        for name in "${names[@]}"; do flags+=(--feature "$name"); done
    fi
    for mode in coarse fine; do
        mode_flag=()
        [[ "$mode" == fine ]] && mode_flag=(--fine)
        started=$SECONDS
        output="$("$root/danger" check "$root/examples/$file" "${flags[@]}" "${mode_flag[@]}" -- --max-states 200000000 2>&1)"
        verdict=$(grep -oE '^(INVARIANT|ASSERTION|LIVENESS|REFINEMENT) |^DEADLOCK|^RESULT: PASS' <<< "$output" | head -1 | sed 's/RESULT: //; s/ $//')
        states=$(grep -oE 'explored [0-9]+ distinct states' <<< "$output" | grep -oE '[0-9]+')
        status=ok
        if [[ "$verdict" != "$expected" ]]; then
            status=MISMATCH
            failures=$((failures + 1))
        fi
        printf '%-8s %-22s %-28s %-6s %-10s %-10s %5ss %s\n' "$status" "$file" "$features" "$mode" "$expected" "${verdict:-none}" "$((SECONDS - started))" "${states:+$states states}"
    done
done < "$root/examples/expected.txt"
if ((failures > 0)); then
    echo "$failures mismatches"
    exit 1
fi
echo "all verdicts as expected in both atomicity modes"
