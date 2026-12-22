#!/usr/bin/env bash
# Check both MIR liveness queries on a real chain above 200,000 states.
# Run on Linux with a built Rattle and the corresponding library sources.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
sources=${RATTLE_SOURCES:-$repo/rattle/rattle}
compiler=${RATTLE:-$sources/build/fast/rattle}
if [[ ! -x "$compiler" ]]; then
    echo "Set RATTLE to the built compiler and RATTLE_SOURCES to the matching Rattle source directory." >&2
    exit 2
fi
compiler=$(realpath "$compiler")
cd "$sources"
source bootstrap/steps.sh
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

lib=core,os,access,heap,global,alloc,std
interfaces=()
mirs=()
for crate in $(crates library/std); do
    unit=$(name "$crate")
    flags=(--library-crates "$lib" --crate-name "$unit")
    for dep in $(dependencies "$crate"); do
        flags+=(--interface "$work/$(name "$dep").interface" --codegen-interface "$work/$(name "$dep").rtc")
    done
    "$compiler" interface "${flags[@]}" --output "$work/$unit.interface" --codegen-output "$work/$unit.rtc" "$(root "$crate")"
    "$compiler" mir "${flags[@]}" --output "$work/$unit.mir" "$(root "$crate")"
    interfaces+=(--interface "$work/$unit.interface" --codegen-interface "$work/$unit.rtc")
    mirs+=("$work/$unit.mir")
done

cat > "$work/atomic.rs" <<'RUST'
// expect [] => pass;
use std::sync::atomic::{AtomicUsize, Ordering};
static STEP: AtomicUsize = AtomicUsize::new(0);
const MAX: usize = 210_003;
pub fn always() -> bool { true }
pub fn bounded() -> bool { STEP.load(Ordering::SeqCst) <= MAX }
pub fn no_first_store() -> bool { STEP.load(Ordering::SeqCst) != 1 }
pub fn done() -> bool { STEP.load(Ordering::SeqCst) == MAX }
fn main() {
    for k in 0..MAX {
        STEP.store(k + 1, Ordering::SeqCst);
    }
}
RUST
"$compiler" mir --library-crates "$lib" --crate-name atomic_chain "${interfaces[@]}" \
    --output "$work/atomic.mir" "$work/atomic.rs"

explore_chain() {
    local mode=$1 code=0 summary
    shift
    "$compiler" interpret --crate-name atomic_chain --output "$work/$mode.end" \
        --explore --sequential --model-heap --opaque heap,global,alloc,std::sync::arc --waiting 64 \
        --leads-to always,done --eventually-always "done" "$@" "${mirs[@]}" "$work/atomic.mir" \
        > "$work/$mode.log" 2>&1 || code=$?
    summary=$(sed -n '/^RESULT: /p' "$work/$mode.log")
    echo "$mode  $summary"
    if [[ "$mode" == replay ]]; then
        if [[ $code == 0 && "$summary" == "RESULT: REPLAYED, 0 states,"* ]] &&
            grep -q '^Replay:' "$work/$mode.log" && [[ $(cat "$work/$mode.end") == REPLAYED ]]; then
            return
        fi
    elif [[ "$mode" == transient ]]; then
        if [[ $code != 0 && "$summary" == "RESULT: FAIL,"* ]] &&
            grep -q 'INVARIANT VIOLATED: .*no_first_store' "$work/$mode.log"; then
            return
        fi
    elif [[ "$mode" == short ]]; then
        if [[ $code != 0 && "$summary" == "RESULT: INCOMPLETE, $limit states,"* ]] &&
            grep -q '^Schedule at the state limit:' "$work/$mode.log" &&
            ! grep -qE '^(RESULT: (PASS|FAIL)|Counterexample:|LIVENESS VIOLATED:)' "$work/$mode.log"; then
            return
        fi
    elif [[ $code == 0 && "$summary" =~ ^RESULT:\ PASS,\ ([0-9]+)\ states, ]]; then
        local count=${BASH_REMATCH[1]}
        if (( count > 200000 )) && [[ "$mode" == unlimited || "$count" == "$states" ]]; then
            states=$count
            return
        fi
    fi
    echo "Unexpected result for $mode (exit $code)" >&2
    tail -n 12 "$work/$mode.log" | cut -c1-200 >&2
    exit 1
}

states=0
explore_chain unlimited
explore_chain exact --max-states "$states"
limit=$((states - 1))
explore_chain short --max-states "$limit"

# A cutoff's script can exceed the host's single-argument size limit.
awk '/ picks; rerun them with --replay / { print $NF; exit }' "$work/short.log" > "$work/picks"
test -s "$work/picks"
explore_chain replay --invariant bounded --replay "@$work/picks"
# The first write violates this condition, but it holds again by the end.
explore_chain transient --invariant no_first_store --replay "@$work/picks"
