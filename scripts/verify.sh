#!/usr/bin/env bash
set -uo pipefail
root=$(cd -P -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
# The shipped examples deliberately explore past the storage guard: their
# visited sets cross three million spilled records at the default budget.
# Keep most of each visited set in memory and acknowledge the disk-backed
# remainder explicitly, so a standing green run never reads like a refusal.
DANGER_STATE_MEMORY_MB="${DANGER_STATE_MEMORY_MB:-8192}"
export DANGER_STATE_MEMORY_MB
quick=false
parallel=false
mir_unwind=false
while (( $# )); do
    case $1 in
        --quick) quick=true ;;
        --parallel) parallel=true ;;
        --mir-unwind) mir_unwind=true ;;
        -h|--help) echo "usage: scripts/verify.sh [--quick] [--parallel] [--mir-unwind]"; exit 0 ;;
        *) echo "unknown option: $1" >&2; exit 2 ;;
    esac
    shift
done

check_example() {
    local example=$1
    # Positional arguments also work on Apple's Bash 3.2 with nounset.
    shift
    if $quick; then set -- --quick "$@"; fi
    # Catching a panic needs compiler-produced unwind facts. The MIR
    # explorer checks one atomicity mode per invocation.
    if $mir_unwind && grep -qF '#![panic(unwind)]' "$example"; then
        "$root/danger" test "$example" "$@" --explorer mir &&
            "$root/danger" test "$example" "$@" --explorer mir --fine
        return
    fi
    "$root/danger" test "$example" -- --allow-slow-storage "$@" \
        2> >(grep -v '^danger: ' >&2)
}

# Give the largest state space its own worker. Only overlap one other
# model at a time, and keep output from the two checkers separate.
pid=
if $parallel && [[ -f $root/examples/paxos.dg ]]; then
    log=$(mktemp "${TMPDIR:-/tmp}/danger-paxos.XXXXXXXX") || exit 1
    trap 'rm -f -- "$log"' EXIT
    check_example "$root/examples/paxos.dg" > "$log" 2>&1 &
    pid=$!
fi
failed=
# mixed_cargo is a Cargo project whose work_queue model needs the MIR
# explorer. Today only the coarse pass carries a same-verdict guarantee:
# under --fine the monitor can end a run while still hot (`violates
# DrainCheck`) where coarse passes it, and the fine step semantics that
# would prove that sound are unproved, so the fine pass waits for that
# work (docs/explorer.md, "Liveness over coarse steps").
if [[ -d $root/examples/mixed_cargo ]]; then
    if "$root/danger" doctor --backend rattle --probe > /dev/null 2>&1; then
        if ! check_example "$root/examples/mixed_cargo" --explorer mir; then
            failed+=" mixed_cargo/mir"
        fi
    else
        echo "skipped examples/mixed_cargo: no Rattle toolchain (see danger doctor)"
    fi
fi
for example in "$root"/examples/*.dg; do
    if [[ -n $pid && $example == "$root/examples/paxos.dg" ]]; then continue; fi
    if ! check_example "$example"; then
        failed+=" ${example##*/}"
    fi
done
if [[ -n $pid ]]; then
    if ! wait "$pid"; then failed+=" paxos.dg"; fi
    cat "$log"
fi
if [[ -n $failed ]]; then
    echo "expectations failed in:$failed"
    exit 1
fi
echo "All executed checks matched. Deferred and skipped expectations have no verdict."
