#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# plant.sh WORK SET LABEL BIN [VAR=VAL ...] : the planted control (plant.py's head says what is planted)
set -u
H=$(cd "$(dirname "$0")" && pwd); cd "$1" || exit 1; W=$2; L=$3; B=$4; shift 4
python3 "$H"/plant.py "$W" "$L" plant || exit 1
python3 "$H"/run.py plant/v planted "$B" "$@" > /dev/null; python3 "$H"/run.py plant/e planted "$B" "$@" > /dev/null
for l in clean planted; do python3 "$H"/sort.py plant $l | grep -E '^(void|admitted|terms asked|terms convert|   (VERDICT|TERM) )' | tr -s ' ' | tr '\n' ';'; echo " <- $l"; done
for k in v e; do sed -i 's/^texts .*/texts (planted on purpose)/' plant/$k/way-planted.txt; done
python3 "$H"/cmp2.py plant clean planted | cut -c1-200
# a fourth fault: a report is lost (emptied): no score may be given, and the comparison is not to be trusted
echo '{"declarations": []}' > "plant/e/$(cat plant/folder.txt)/planted.json"; python3 "$H"/sort.py plant planted | grep -E '^(NO SCORE|LAW 2)' | cut -c1-160; python3 "$H"/cmp2.py plant clean planted | tail -n 2 | cut -c1-160
echo "WANTED: first: void +1; admitted -2; one VERDICT more and one TERM more, both BUG; three families move; failures only in planted: 2; VERDICT: MOVES. Then, with a report emptied: NO SCORE, and VERDICT: NOT TO BE TRUSTED"
