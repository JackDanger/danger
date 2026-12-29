#!/usr/bin/env bash
# Runs every test that `cargo test` runs, with the parts of scripts/test-part.sh side by side.
# Prints a line for each part, and the whole output of a part that fails.
set -euo pipefail
root=$(git -C "$(dirname -- "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)
cargo test --quiet --manifest-path "$root/Cargo.toml" --workspace --no-run
out=$(mktemp -d)
trap 'rm -f -- "$out"/*.txt; rmdir -- "$out"' EXIT
cores=$(getconf _NPROCESSORS_ONLN)
export RUST_TEST_THREADS=${RUST_TEST_THREADS:-$(((cores + 1) / 2))}
parts=(prover soundness units long saved rest)
pids=()
for part in "${parts[@]}"; do
    (
        SECONDS=0
        code=0
        "$root/scripts/test-part.sh" "$part" >"$out/$part.txt" 2>&1 || code=$?
        ((code == 0)) && said=ok || said=FAILED
        echo "$part: $said, $SECONDS s, $(awk '/^test result/ { n += $4 } END { print n + 0 }' "$out/$part.txt") tests passed"
        exit "$code"
    ) &
    pids+=($!)
done
failed=0
for k in "${!pids[@]}"; do
    wait "${pids[$k]}" || { failed=1; cat "$out/${parts[$k]}.txt"; }
done
exit "$failed"
