#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""score.py ROOT LABEL [SET ...]: writes ROOT/score-LABEL.txt: one row a set, a sum line, why pairs were void or not asked, and the groups that DIFFER by kind of match.
If a file or a pair is lost, its first line says NO SCORE: a lost question is neither an answer nor a cure."""

import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
try:
    from .conv import tally
    from .sets import SETS
    from .verdicts import groups, load, row
except ImportError:  # run by its path
    from conv import tally
    from sets import SETS
    from verdicts import groups, load, row

root, label = sys.argv[1:3]
sets = sys.argv[3:] or SETS
H = (
    "set",
    "groups",
    "two",
    "ge2",
    "asked",
    "differ",
    "gdiff",
    "undec",
    "void",
    "notask",
    "lost",
    "lasked",
    "ldiffer",
    "lgdiff",
    "oasked",
    "odiffer",
)
F = "%-6s %7d %5d %7d %7d %7d %6d %5d %5d %6d %5d %7d %7d %6d %7d %7d"
lines = [F.replace("d", "s") % H]
tot = collections.Counter()
why = collections.Counter()
kinds = collections.Counter()
gk = collections.Counter()
errs = collections.Counter()
cl = collections.Counter()
for s in sets:
    res, bad = load(root, s, label)
    G = groups(res)
    two = sum(1 for g, ks in G.items() if row(g, ks, res)[0] == "TWO")
    ge2 = sum(1 for g, ks in G.items() if sum(res[k][0] == "admitted" for k in ks) >= 2)
    c, w, k, rows, prs = tally(root, s, label, write=False)
    gd = sum(1 for v in rows.values() if v[0] == "DIFFER")
    sg = len(set(p[0] for p in prs if p[3] == "DIFFER" and p[7] == "letter"))
    for x in ("letter", "gamma", "open", "regime", "text"):
        cl[x + " asked"] += c["CONVERT " + x] + c["DIFFER " + x]
        cl[x + " differ"] += c["DIFFER " + x]
    why.update(w)
    kinds.update(k)
    seen = set()
    for p in prs:
        if p[3] == "DIFFER":
            errs[p[4]] += 1
            if p[0] not in seen:
                seen.add(p[0])
                gk[p[5]] += 1
    v = (
        s,
        len(G),
        two,
        ge2,
        c["CONVERT"] + c["DIFFER"],
        c["DIFFER"],
        gd,
        c["UNDECIDED"],
        c["VOID"],
        c["NOT ASKED"],
        c["LOST"] + len(bad),
        c["CONVERT letter"] + c["DIFFER letter"],
        c["DIFFER letter"],
        sg,
        c["CONVERT open"] + c["DIFFER open"],
        c["DIFFER open"],
    )
    lines.append(F % v)
    for n, x in zip(H[1:], v[1:], strict=False):
        tot[n] += x
    tot["bad"] += len(bad)
lines.append(F % (("SUM",) + tuple(tot[n] for n in H[1:])))
lines.append("")
lines.append(
    "groups: groups of the set; two: at two verdicts; ge2: with two or more members admitted; asked: pairs with an answer; differ: pairs that do not convert;"
)
lines.append(
    "gdiff: groups with such a pair; undec: questions refused for a reason other than the terms; void: pairs whose controls failed; notask: pairs that could not be written;"
)
lines.append("lost: pairs and first-half folders with no usable report.")
lines.append(
    "lasked, ldiffer, lgdiff: the same among LETTER pairs (one text, same unfolding, same binders, whole types convert): Law 1 to the letter. oasked, odiffer: OPEN pairs (one text, OWN binders differ): no law."
)
lines.append(
    "By class, asked / differ: "
    + "; ".join(
        "%s %d / %d" % (x, cl[x + " asked"], cl[x + " differ"])
        for x in ("letter", "gamma", "open", "regime", "text")
    )
    + "."
)
lines.append(
    "THE LAW REACHES letter (to the letter) and gamma (to the letter after weakening Γ: one member has module parameters that the other lacks). open, regime and text are OUTSIDE it: open (own binders differ) measures what is bound again by dependence."
)
lines.append("")
lines.append("Why pairs have no answer:")
lines += ["  %6d %s" % (v, k) for k, v in why.most_common()]
lines.append(
    "The groups that differ, by kind of match of the first member (groups, pairs):"
)
lines += ["  %6d %6d %s" % (v, kinds[k], k) for k, v in gk.most_common()]
lines.append("antt's error on the pairs that differ:")
lines += ["  %6d %s" % (v, k) for k, v in errs.most_common()]
sumline = lines[len(sets) + 1]
if tot["lost"]:
    lines.insert(
        0,
        "NO SCORE: %d lost. The figures below are what remains; they are no score."
        % tot["lost"],
    )
open(os.path.join(root, "score-%s.txt" % label), "w").write("\n".join(lines) + "\n")
print(("NO SCORE (%d lost) " % tot["lost"] if tot["lost"] else "") + sumline)
