#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""conv.py ROOT LABEL [SET ...]: the second half of Law 1, one row a group; counts by set.

Reads SET.conv.LABEL: law-index.json and the report LABEL.json. A pair is
  CONVERT    the question was admitted;
  DIFFER     it was refused as a TypeMismatch and all its controls were admitted;
  UNDECIDED  it was refused for another reason (a step limit, say), by kind: the terms were not compared;
  VOID       a control failed (a member against its copy, or the question itself not well typed): not a failure of the law;
  NOT ASKED  mkconv could not write it (by reason);
  LOST       the folder has no usable report, or a line is missing from it, or a member admitted in the first half is refused here: nothing can be said.
A group takes DIFFER if any pair differs; else LOST, UNDECIDED if any is; CONVERT if all convert; CONVERT* if some do and the rest are void or not asked; else VOID; else NOT ASKED.
A pair has a class. LETTER: one text, read with the same definitions unfolded, at the same number of binders, whole types converting as they stand (lawq): Law 1 to the letter.
GAMMA: the same, but that one member stands under module parameters which the other lacks (own binders alike): to the letter after weakening Γ.
OPEN: one text, but the two members' OWN binders differ; asked at the union of both. NO LAW REACHES IT (A ≢ A′, the clause heads differ in arity, and 1.5's first bullet): it measures what trunk binds again by dependence.
REGIME: one text, read with different definitions unfolded. TEXT: two different bodies (a clause against an elim, say): the group's name joins them, not the law.
Rows go to ROOT/conv-SET-LABEL.txt, pairs to ROOT/pairs-SET-LABEL.tsv (g, first, k, verdict, why, kind of match, size, class, error's first 160 characters).
"""

import collections
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
try:
    from .sets import SETS
    from .verdicts import read_report
except ImportError:  # run by its path
    from sets import SETS
    from verdicts import read_report


def report(d, label):
    j = read_report(os.path.join(d, label + ".json"))
    if j is None:
        return None
    r = {}
    for x in j["declarations"]:
        e = (x.get("errors") or [{}])[0]
        r[x["name"].split(".")[-1]] = (
            x["status"],
            e.get("kind", ""),
            (e.get("message") or e.get("text") or ""),
        )
    return r


def judge(p, r):
    """(verdict, detail) of one pair, against the folder's report r."""
    if r is None:
        return "LOST", "no usable report"
    for n in ("first", "k", "h1", "hk", "c1", "ck", "s", "e", "q"):
        if p[n] not in r:
            return "LOST", "a line is missing from the report"
    for name, what in ((p["first"], "first member"), (p["k"], "member")):
        if r[name][0] != "admitted":
            return (
                "LOST",
                what + " refused in the sister text, admitted in the first half",
            )
    for h, what in ((p["h1"], "copy"), (p["hk"], "copy")):
        if r.get(h, ("?",))[0] != "admitted":
            return "VOID", "copy of a member not admitted: " + r.get(h, ("?", "?"))[1]
    for c in (p["c1"], p["ck"]):
        v = r.get(c, ("?", "missing"))
        if v[0] != "admitted":
            return "VOID", "control against the copy refused: " + (v[1] or v[0])
    v = r.get(p["s"], ("?", "missing"))
    if v[0] != "admitted":
        return "VOID", "the question is not well typed: " + (v[1] or v[0])
    v = r.get(p["e"], ("?", "missing"))
    if v[0] == "admitted":
        return "CONVERT", ""
    if v[0] == "rejected" and v[1] == "TypeMismatch":
        return "DIFFER", v[1]
    return "UNDECIDED", v[1] or v[0]


def tally(root, s, label, write=True):
    R = os.path.join(root, "%s.conv.%s" % (s, label))
    c = collections.Counter()
    why = collections.Counter()
    kinds = collections.Counter()
    rows = {}
    prs = []
    if not os.path.isdir(R):
        c["LOST"] += 1
        why["no sister set"] += 1
    for d in sorted(os.listdir(R)) if os.path.isdir(R) else []:
        f = os.path.join(R, d)
        if not os.path.isdir(f):
            continue
        ix = json.load(open(os.path.join(f, "law-index.json")))
        r = report(f, label)
        if r is None:
            c["files lost"] += 1
        per = collections.defaultdict(list)
        for p in ix["pairs"]:
            v, w = judge(p, r)
            g = p["g"]
            per[g].append((p["k"], v, w))
            q = r.get(p["q"], ("?", "")) if r else ("?", "")
            # LETTER: one text (binders' names in the bodies too), same regime, the same binders, whole types convert (lawq). GAMMA: the same but that one member has module parameters which the other lacks, own binders alike:
            # to the letter after weakening Γ. OPEN: the members' OWN binders differ: two texts at two types, and 1.5's first bullet: NO LAW; it measures what is bound again.
            cls = (
                "text"
                if not p["text"]
                else "regime"
                if not p["regime"]
                else ("letter" if p.get("textb", True) else "text")
                if p.get("sameb", True) and q[0] == "admitted"
                else "gamma"
                if p.get("ownsame")
                and not p.get("sameb", True)
                and p.get("textb", True)
                else "open"
            )
            if (
                v in ("CONVERT", "DIFFER")
                and p["text"]
                and p["regime"]
                and p.get("sameb", True)
                and q[0] != "admitted"
                and q[1] != "TypeMismatch"
            ):
                v, w = (
                    "UNDECIDED",
                    "lawq refused otherwise than by the types: " + (q[1] or q[0]),
                )  # else a limit at lawq would move a LETTER pair to OPEN unseen
            msg = (
                " ".join(r.get(p["e"], ("", "", ""))[2].split())[:160]
                if r and v == "DIFFER"
                else ""
            )
            prs.append((g, p["first"], p["k"], v, w, p["kind"], p["size"], cls, msg))
            c[v] += 1
            c[v + " " + cls] += 1
            if v in ("VOID", "UNDECIDED", "LOST"):
                why[v + ": " + w] += 1
            if v == "DIFFER":
                kinds[p["kind"]] += 1
        for p in ix["notasked"]:
            per[p["g"]].append((p["k"], "NOT ASKED", p["why"]))
            prs.append(
                (p["g"], p["first"], p["k"], "NOT ASKED", p["why"], "", 0, "", "")
            )
            c["NOT ASKED"] += 1
            why["not asked: " + p["why"]] += 1
        for g, v in per.items():
            vs = set(x[1] for x in v)
            st = (
                "DIFFER"
                if "DIFFER" in vs
                else "LOST"
                if "LOST" in vs
                else "UNDECIDED"
                if "UNDECIDED" in vs
                else "CONVERT"
                if vs == {"CONVERT"}
                else "CONVERT*"
                if "CONVERT" in vs
                else "VOID"
                if "VOID" in vs
                else "NOT ASKED"
            )
            rows[g] = (st, [x for x in v if x[1] != "CONVERT"])
    if write:
        with open(os.path.join(root, "conv-%s-%s.txt" % (s, label)), "w") as o:
            for g in sorted(rows):
                o.write(
                    "%s %s %s\n"
                    % (
                        g,
                        rows[g][0],
                        " ".join(
                            "%s=%s:%s" % (k, v, w.replace(" ", "_"))
                            for k, v, w in rows[g][1]
                        ),
                    )
                )
        with open(os.path.join(root, "pairs-%s-%s.tsv" % (s, label)), "w") as o:
            for p in prs:
                o.write("\t".join(str(x) for x in p) + "\n")
    return c, why, kinds, rows, prs


if __name__ == "__main__":
    root, label = sys.argv[1:3]
    sets = sys.argv[3:] or SETS
    tot = collections.Counter()
    wh = collections.Counter()
    for s in sets:
        c, why, kinds, rows, prs = tally(root, s, label)
        gd = sum(1 for v in rows.values() if v[0] == "DIFFER")
        print(
            "%-6s pairs convert %6d differ %5d undecided %4d void %5d notasked %5d lost %4d groups differ %4d"
            % (
                s,
                c["CONVERT"],
                c["DIFFER"],
                c["UNDECIDED"],
                c["VOID"],
                c["NOT ASKED"],
                c["LOST"],
                gd,
            )
        )
        tot.update(c)
        tot["gd"] += gd
        wh.update(why)
    print(
        "%-6s pairs convert %6d differ %5d undecided %4d void %5d notasked %5d lost %4d groups differ %4d"
        % (
            "SUM",
            tot["CONVERT"],
            tot["DIFFER"],
            tot["UNDECIDED"],
            tot["VOID"],
            tot["NOT ASKED"],
            tot["LOST"],
            tot["gd"],
        )
    )
    for k, v in wh.most_common(14):
        print("   %6d %s" % (v, k))
