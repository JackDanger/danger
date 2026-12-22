#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# full.sh WORK SET LABEL BIN [VAR=VAL ...]: SET is old, wide, dim or own. Writes the set under WORK if it is not there, runs both halves, sorts the failures.
set -eu
H=$(cd "$(dirname "$0")" && pwd); T=$1; W=$2; L=$3; B=$4; shift 4
[[ -f "$T/$W/meta.json" ]] || python3 "$H/gensw.py" "$T/$W" 40 "$W" > /dev/null
python3 "$H/run.py" "$T/$W/v" "$L" "$B" "$@"
python3 "$H/run.py" "$T/$W/e" "$L" "$B" "$@"
python3 "$H/sort.py" "$T/$W" "$L" > /dev/null
grep -E '^(NO SCORE|LAW 2|families|bases|instances|void|admitted|terms|THE SCORE|   (VERDICT|TERM))' "$T/$W/score-$L.txt" | cut -c1-200
