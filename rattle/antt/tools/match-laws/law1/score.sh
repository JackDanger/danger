#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# score.sh LABEL BIN [VAR=VAL ...]: everything in a row for one way of running antt, and score-LABEL.txt.
# ROOT: the folder that holds the sets; SETS: their names; REUSE=1 keeps LABEL's first-half reports and runs from the questions on.
set -eu
H=$(cd "$(dirname "$0")" && pwd); ROOT=${ROOT:?the folder that holds the sets}
L=$1; B=$2; shift 2
read -r -a ALL <<< "${SETS:?the names of the sets}"
CSV=$(echo "${ALL[@]}" | tr ' ' ,)
if [[ -n "${REUSE:-}" ]]; then RECORD_ONLY=1 python3 "$H"/run.py "$ROOT" "$CSV" "$L" "$B" "$@"; else python3 "$H"/run.py "$ROOT" "$CSV" "$L" "$B" "$@" > "$ROOT"/run1-"$L".txt; fi
python3 "$H"/verdicts.py "$ROOT" "$L" "${ALL[@]}" > "$ROOT"/verdicts-"$L".txt
python3 "$H"/mkconv.py "$ROOT" "$L" "${ALL[@]}" > "$ROOT"/mkconv-"$L".txt
python3 "$H"/mktwo.py "$ROOT" "$L" "${ALL[@]}" > "$ROOT"/mktwo-"$L".txt
python3 "$H"/run.py "$ROOT" "$(for s in "${ALL[@]}"; do echo -n "$s.conv.$L,"; done | sed 's/,$//')" "$L" "$B" "$@" > "$ROOT"/run2-"$L".txt
python3 "$H"/conv.py "$ROOT" "$L" "${ALL[@]}" > "$ROOT"/convsum-"$L".txt
python3 "$H"/score.py "$ROOT" "$L" "${ALL[@]}"
{ echo; echo "THE GROUPS AT TWO VERDICTS, SORTED (sorttwo.py's head says what each sort is):"; python3 "$H"/sorttwo.py "$ROOT" "$L" "${ALL[@]}"; echo; echo "runs that wrote to stderr: $(find "$ROOT" -name "$L.err" -size +0 | wc -l); with 'panicked': $(find "$ROOT" -name "$L.err" -size +0 -print0 | xargs -0 -r grep -l panicked | wc -l)"; } >> "$ROOT"/score-"$L".txt
