#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""compare.py BEFORE.tsv AFTER.tsv   (two tables of table.py, over the same texts)

Holds AFTER to BEFORE, declaration by declaration, and prints by class what moved. Exit status 1 if a BAR is broken:
  LOST      a declaration of a text with no hole that BEFORE admits and AFTER does not;
  PANIC     a text on which AFTER prints a panic, or gives no report, and BEFORE did not.
Counted, and no bar: declarations gained; sketches (texts with a hole) that stood and no longer stand; refusals whose kinds moved; admitted declarations whose body's hash
moved; steps, in sum and the largest rises."""

import sys
from collections import Counter


def load(p):
    return {
        (r[0], r[1]): r
        for r in (l.rstrip("\n").split("\t") for l in open(p, encoding="utf8"))
    }


a, b = load(sys.argv[1]), load(sys.argv[2])
ks = [k for k in a if k in b]


def short(k):
    return "/".join(k[0].split("/")[-2:]).replace(".antt", "") + ":" + k[1]


_sk = {}


def sketch(f):
    if f not in _sk:
        try:
            _sk[f] = any(
                "?" in l or "{!" in l
                for l in open(f, encoding="utf8")
                if not l.lstrip().startswith("--")
            )
        except OSError:
            _sk[f] = False
    return _sk[f]


# (The report's statuses: admitted, has-holes, unsolved, rejected, skipped. A sketch that leaves a blank unsolved beside its hole keeps 'has-holes', and antt exits 1 on it:
# it does not stand.)
stands = lambda r: r[2] == "admitted" or (r[2] == "has-holes" and r[8] == "0")
print(
    "declarations in both",
    len(ks),
    "| only before",
    len(a) - len(ks),
    "| only after",
    len(b) - len(ks),
)
lost = [k for k in ks if stands(a[k]) and not stands(b[k])]
lost_fin, lost_sk = (
    [k for k in lost if not sketch(k[0])],
    [k for k in lost if sketch(k[0])],
)
gained = [k for k in ks if not stands(a[k]) and stands(b[k])]
pa, pb = (
    {r[0] for r in a.values() if r[7] or r[1] == "-"},
    {r[0] for r in b.values() if r[7] or r[1] == "-"},
)
print(
    "LOST (finished texts)", len(lost_fin), [(short(k), b[k][3]) for k in lost_fin][:25]
)
print(
    "PANIC or no report, new",
    len(pb - pa),
    sorted("/".join(f.split("/")[-2:]) for f in pb - pa)[:15],
    "| gone",
    len(pa - pb),
)
print("gained", len(gained), Counter(a[k][3] for k in gained).most_common(8))
print(
    "sketches that no longer stand",
    len(lost_sk),
    Counter(b[k][3] for k in lost_sk).most_common(8),
    [short(k) for k in lost_sk][:12],
)
kinds = [k for k in ks if not stands(a[k]) and not stands(b[k]) and a[k][3] != b[k][3]]
print(
    "refusals whose kinds moved",
    len(kinds),
    Counter((a[k][3], b[k][3]) for k in kinds).most_common(10),
)
both = [k for k in ks if stands(a[k]) and stands(b[k])]
hashes = [k for k in both if a[k][6] != b[k][6]]
print(
    "admitted by both",
    len(both),
    "| body hash moved",
    len(hashes),
    [short(k) for k in hashes][:12],
)
for name, i in (("elaboration", 4), ("kernel", 5)):
    up = sorted(
        (
            (int(b[k][i]) - int(a[k][i]), short(k), a[k][i], b[k][i])
            for k in both
            if int(b[k][i]) > int(a[k][i])
        ),
        reverse=True,
    )
    print(
        name,
        "steps in sum",
        sum(int(a[k][i]) for k in both),
        "->",
        sum(int(b[k][i]) for k in both),
        "| rise on",
        len(up),
        up[:6],
    )
sys.exit(1 if lost_fin or (pb - pa) else 0)
