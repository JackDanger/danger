#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""plantm.py ROOT LABEL OUT N: a mutation test of the comparer. Draws N pairs that CONVERT under LABEL, spread over the sets, and writes OUT/plantm:
the same texts with the k-th member's body changed, 'zero' to '(suc zero)' in one right-hand side. Run the set as any other: a mutant that is still
admitted must come out DIFFER against the first member, or the comparer cannot see a change of body. Writes OUT/plantm-list.tsv: folder, group, first, k.
"""

import collections
import os
import random
import re
import shutil
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
try:
    from .mkconv import read_defs, word
    from .sets import SETS
except ImportError:  # run by its path
    from mkconv import read_defs, word
    from sets import SETS

root, label, out, n = sys.argv[1:5]
n = int(n)
rnd = random.Random(1111)
cand = []
for s in SETS:
    f = os.path.join(root, "pairs-%s-%s.tsv" % (s, label))
    if not os.path.exists(f):
        continue
    for l in open(f, encoding="utf8"):
        p = l.rstrip("\n").split("\t")
        if p[3] == "CONVERT":
            cand.append((s, p[0], p[1], p[2]))
rnd.shuffle(cand)
by = collections.defaultdict(list)
for c in cand:
    by[c[0]].append(c)
pick = []
while len(pick) < n and any(by.values()):
    for s in list(by):
        if by[s]:
            pick.append(by[s].pop())
O = os.path.join(out, "plantm")
shutil.rmtree(O, ignore_errors=True)
fold = collections.defaultdict(list)
for s, g, first, k in pick:
    fold[(s, g.split("/")[0])].append((g, first, k))
tried = 0
with open(os.path.join(out, "plantm-list.tsv"), "w") as o:
    for (s, d), L in sorted(fold.items()):
        src = os.path.join(root, s, d)
        text = open(os.path.join(src, "Lib.antt"), encoding="utf8").read()
        lines, defs = read_defs(text)
        edits = 0
        for g, first, k in L:
            m = defs.get(k)
            if m is None or m.mut:
                continue
            for i in range(m.first + 1, m.last):
                l = lines[i]
                c = l.find("=")
                if c < 0 or not word("zero", l[c:]):
                    continue
                lines[i] = l[:c] + re.sub(
                    r"(?<![^\s()\[\]{},;.])zero(?![^\s()\[\]{},;.])",
                    "(suc zero)",
                    l[c:],
                    count=1,
                )
                o.write("%s__%s\t%s__%s\t%s\t%s\n" % (s, d, s, g, first, k))
                edits += 1
                break
        tried += edits
        if edits:
            dst = os.path.join(O, "%s__%s" % (s, d))
            os.makedirs(dst)
            open(os.path.join(dst, "Lib.antt"), "w", encoding="utf8").write(
                "\n".join(lines)
            )
            shutil.copy(os.path.join(src, "antt-project.json"), dst)
print(
    "candidates", len(cand), "drawn", len(pick), "mutated", tried, "folders", len(fold)
)
