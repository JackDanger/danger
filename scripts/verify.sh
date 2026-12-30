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
complete=false
parallel=false
mir_unwind=false
only=
skip=
while (( $# )); do
    case $1 in
        --quick) quick=true ;;
        --complete) complete=true ;;
        --parallel) parallel=true ;;
        --mir-unwind) mir_unwind=true ;;
        --only) only+=" ${2:?--only needs an example name} "; shift ;;
        --skip) skip+=" ${2:?--skip needs an example name} "; shift ;;
        -h|--help) echo "usage: scripts/verify.sh [--quick] [--complete] [--parallel] [--mir-unwind] [--only NAME]... [--skip NAME]..."; exit 0 ;;
        *) echo "unknown option: $1" >&2; exit 2 ;;
    esac
    shift
done

# The Cargo projects call nothing outside their models, so the local checker judges them.
models=("$root"/examples/{mixed_cargo,cargo_companion} "$root"/examples/*.dg "$root"/bench/agent/*/*.dg "$root"/bench/native/*.dg)
for name in $only $skip; do
    if [[ " ${models[*]##*/} " != *" $name "* ]]; then
        echo "no such example: $name" >&2
        exit 2
    fi
done

selected() {
    [[ ( -z $only || $only == *" $1 "* ) && $skip != *" $1 "* ]]
}

# With --complete, a case that got no verdict fails the run.
judged() {
    if ! $complete; then cat; return; fi
    awk '{ print; fflush() } /^[0-9]+ matched.*(deferred|skipped)/ { gap = 1 } END { exit gap }'
}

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
    "$root/danger" test "$example" "$@" -- --allow-slow-storage \
        2> >(grep -v '^danger: ' >&2) | judged
}

# Give the largest state space its own worker. Only overlap one other
# model at a time, and keep output from the two checkers separate.
pid=
if $parallel && selected paxos.dg && [[ -f $root/examples/paxos.dg ]]; then
    log=$(mktemp "${TMPDIR:-/tmp}/danger-paxos.XXXXXXXX") || exit 1
    trap 'rm -f -- "$log"' EXIT
    check_example "$root/examples/paxos.dg" > "$log" 2>&1 &
    pid=$!
fi
failed=
for example in "${models[@]}"; do
    if ! selected "${example##*/}"; then continue; fi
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
