#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# plantm.sh LABEL BIN N [VAR=VAL ...]: mutants of pairs that convert under LABEL (after score.sh LABEL): how many does the comparer see?
set -u
H=$(cd "$(dirname "$0")" && pwd); ROOT=${ROOT:?the folder that holds the sets}; O=$ROOT/mutants
L=$1; B=$2; N=$3; shift 3
mkdir -p "$O"
python3 "$H"/plantm.py "$ROOT" "$L" "$O" "$N"
python3 "$H"/run.py "$O" plantm "$L" "$B" "$@"
python3 "$H"/verdicts.py "$O" "$L" plantm
python3 "$H"/mkconv.py "$O" "$L" plantm
python3 "$H"/run.py "$O" plantm.conv."$L" "$L" "$B" "$@"
python3 "$H"/conv.py "$O" "$L" plantm | tail -n 4
python3 - "$O" "$L" <<'E'
import sys, os, collections
O, L = sys.argv[1:3]
want = {}
for l in open(O + '/plantm-list.tsv', encoding='utf8'):
    f, g, a, k = l.rstrip('\n').split('\t')
    want[(f, k)] = a
c = collections.Counter()
seen = {}
for l in open(O + '/pairs-plantm-%s.tsv' % L, encoding='utf8'):
    p = l.rstrip('\n').split('\t')
    seen[(p[0].split('/')[0], p[2])] = p[3]
miss = []
for (f, k), a in want.items():
    v = seen.get((f, k), 'MUTANT NOT IN A PAIR')
    c[v] += 1
    if v == 'CONVERT':
        miss.append(f + '/' + k)
print('mutants by verdict', dict(c))
open(O + '/plantm-missed-%s.txt' % L, 'w').write('\n'.join(miss) + '\n')
E
