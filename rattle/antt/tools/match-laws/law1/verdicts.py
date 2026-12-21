#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""verdicts.py ROOT LABEL [SET ...]: one row a group; counts by set.

A group is a declaration at several spellings that convert: names gNAME-spelling in one folder's text, the
spelling being what stands after the last '-'. A row: folder/gNAME, then ALL, NONE kind/kind, or TWO spelling=verdict ...
Rows go to ROOT/verdicts-SET-LABEL.txt; the printed line of a set is: n (declarations), groups, all, none, two, and lost (folders with no usable report).
The old kit's 'two' is this 'two' (a group with more than one status). A report is LOST if it is missing, does not parse, or holds no declarations or a stop,
unless known-empty.txt names the folder: those texts (mutated fixtures, one generated folder) are refused whole by trunk too, and stand there by name.
"""

import collections
import json
import os
import sys


def known_empty():
    f = os.path.join(sys.argv[1], "known-empty.txt")
    return set(open(f).read().split()) if os.path.exists(f) else set()


def read_report(f):
    """The report at f, or None if it is missing, does not parse, or holds no declarations, or stopped."""
    try:
        j = json.load(open(f))
    except Exception:
        return None
    return j if j.get("declarations") and not j.get("stopped") else None


def load(root, s, label):
    """{folder/name: (status, kind, message)} and the list of folders lost."""
    res, bad = {}, []
    R = os.path.join(root, s)
    ke = known_empty()
    for d in sorted(os.listdir(R)):
        f = os.path.join(R, d, label + ".json")
        if not os.path.isdir(os.path.join(R, d)):
            continue
        j = read_report(f)
        if j is None:
            if s + "/" + d not in ke or not os.path.exists(f):
                bad.append(d)
            continue
        for x in j["declarations"]:
            n = x["name"].split(".")[-1]
            e = (x.get("errors") or [{}])[0]
            res[d + "/" + n] = (
                x["status"],
                e.get("kind", ""),
                (e.get("message") or e.get("text") or "")[:400],
            )
    return res, bad


def groups(res):
    """{folder/gNAME: [folder/gNAME-spelling, ...]}, groups of two or more, members in the report's order."""
    G = collections.defaultdict(list)
    for k in res:
        n = k.split("/")[-1]
        if "-" in n and n.startswith("g"):
            G[k.rsplit("-", 1)[0]].append(k)
    return {g: v for g, v in G.items() if len(v) > 1}


def row(g, ks, res):
    v = [(k.rsplit("-", 1)[1], res[k]) for k in ks]
    st = set(x[1][0] for x in v)
    if len(st) > 1:
        return "TWO", " ".join(
            "%s=%s" % (s, "ok" if r[0] == "admitted" else (r[1] or r[0])) for s, r in v
        )
    if st == {"admitted"}:
        return "ALL", ""
    return "NONE", "/".join(sorted(set(r[1] or r[0] for s, r in v)))


if __name__ == "__main__":
    try:
        from .sets import SETS
    except ImportError:  # run by its path
        from sets import SETS

    root, label = sys.argv[1:3]
    sets = sys.argv[3:] or SETS
    tot = collections.Counter()
    for s in sets:
        res, bad = load(root, s, label)
        G = groups(res)
        c = collections.Counter()
        with open(os.path.join(root, "verdicts-%s-%s.txt" % (s, label)), "w") as o:
            for g in sorted(G):
                a, b = row(g, G[g], res)
                c[a] += 1
                o.write("%s %s %s\n" % (g, a, b))
        print(
            "%-6s n %6d groups %5d all %5d none %5d two %4d lost %d"
            % (s, len(res), len(G), c["ALL"], c["NONE"], c["TWO"], len(bad))
        )
        tot.update(
            {
                "n": len(res),
                "groups": len(G),
                "all": c["ALL"],
                "none": c["NONE"],
                "two": c["TWO"],
                "lost": len(bad),
            }
        )
    print(
        "%-6s n %6d groups %5d all %5d none %5d two %4d lost %d"
        % (
            "SUM",
            tot["n"],
            tot["groups"],
            tot["all"],
            tot["none"],
            tot["two"],
            tot["lost"],
        )
    )
