#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# run.sh TEST pairs|seeds|outputs. See README.md.
set -u -o pipefail

here=$(dirname "$(realpath "$0")") test=$(realpath "$1") mode=$2 jobs=$(nproc)
step=$((jobs * ${EVERY:-1})) programs="runs no_main bad_names bad_impls bad_bodies"
work=$(mktemp -d) && cd "$work" || exit
trap 'rm -r "$work"' EXIT

# start PROGRAM FIRST
start() {
    exec "$test" "$here/../../../../library" "$here/programs" "$1" "$mode" "$2" $step
}

# share PROGRAM FIRST: one job's cases, with a line for each. After a crash or a hang it goes on.
# The test's memory grows with each case, so it also starts again after every 300.
share() {
    local next=$2 first word rest case output left
    while [ -n "$next" ]; do
        first=$next next= case= left=300
        exec {output}< <(start "$1" "$first" 2> "errors$2")
        while read -r -t 600 word rest <&$output; do
            case $word in
            case)
                ((--left >= 0)) || break
                case=$rest next=$((${rest%% *} + step))
                ;;
            built) echo "$(execute "./$rest") $1 $case $rest" ;;
            end) return ;;
            *) echo "$word $1 $case $rest" ;;
            esac
        done
        kill $!
        exec {output}<&-
        wait $!
        ((left < 0)) || echo "stopped $1 $case $(tail -n 1 "errors$2")"
    done
}

execute() {
    timeout 10 "$1" < /dev/null > /dev/null
    if (($? == 42)); then echo ran; else echo miscompiled; fi
    rm "$1"
}

wait_for_jobs() {
    local job status=0
    for job in "${started[@]}"; do wait "$job" || status=1; done
    ((status == 0)) || { echo "a job failed" >&2; exit 1; }
}

started=()
if [ "$mode" = outputs ]; then
    for program in $programs; do
        start $program 0 > /dev/null &
        started+=($!)
    done
    wait_for_jobs
    sha256sum $programs
    exit
fi

for ((job = 0; job < jobs; job++)); do
    for program in $programs; do
        share $program $job
    done > results$job 2> /dev/null &
    started+=($!)
done
wait_for_jobs

cut -d ' ' -f 1,2 results* | sort | uniq -c
for program in $programs; do
    grep -q "^[a-z]* $program " results* || { echo "$program had no case" >&2; exit 1; }
done
! grep -hvE '^(ran|same|refused) ' results* && grep -q '^ran ' results*
