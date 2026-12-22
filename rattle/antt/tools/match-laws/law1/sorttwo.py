#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""sorttwo.py ROOT LABEL [SET ...]: the groups at two verdicts, SORTED (mktwo.py wrote the questions; antt has run). Each refused member beside the first admitted one is
  LIMIT         refused for a resource limit: cost is not invariant under conversion (1.5)
  TWO TEXTS     the two members' clauses are not one text (1.5: another text)
  NOT ONE TYPE  the identity from the one whole type to the other is refused (binders differ, or the group is one by name alone)
  K3            one text, one type, and the spellings differ ONLY beneath a formal V, hcom, box, cap, vin, vproj, at places where one of them names an OWN binder of the declaration (the nearest that a walk over text comes to
                "spells a variable that a step removes", where a witness is wanted; a part over Γ or closed terms alone is no excuse); or they differ elsewhere too, but the hybrid with the admitted member's spelling at
                those places is ADMITTED: the refusal needs them: nothing is claimed there yet (1.3)
  PLAIN         one text, one type, no such place; or the hybrid (whose type is one with the admitted member's: a control) is refused with the member's own kind: A FAILURE OF LAW 1's VERDICT HALF
  UNSETTLED     mixed, and no hybrid could be written (a mutual block), or its control fails, or it is refused with another kind, or a report is missing; UNREAD: a signature that mkconv's reader does not read
A group takes the worst of its members': PLAIN, UNSETTLED, UNREAD, K3, LIMIT, TWO TEXTS, NOT ONE TYPE. Rows: ROOT/two-LABEL.tsv (set, group, sort, member, member's sort, antt's kind, tag, the hybrid's verdict)."""

import collections
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
try:
    from .conv import report
    from .sets import SETS
except ImportError:  # run by its path
    from conv import report
    from sets import SETS

ORDER = ["PLAIN", "UNSETTLED", "UNREAD", "K3", "LIMIT", "TWO TEXTS", "NOT ONE TYPE"]
root, label = sys.argv[1:3]
tot = collections.Counter()
kinds = collections.Counter()
how = collections.Counter()
rows = []
print("%-6s %6s " % ("set", "two") + " ".join("%12s" % o for o in ORDER))
for s in sys.argv[3:] or SETS:
    R = os.path.join(root, "%s.conv.%s" % (s, label))
    G = collections.defaultdict(list)
    for d in sorted(os.listdir(R)) if os.path.isdir(R) else []:
        p = os.path.join(R, d, "two-index.json")
        if not os.path.isfile(p):
            continue
        r = report(os.path.join(R, d), label) or {}
        for e in json.load(open(p)):
            st = lambda n: r.get(n, ("missing", ""))  # noqa: B023
            y = ""
            if e["kind"] == "ResourceLimit":
                v = "LIMIT"
            elif e["t"] is None:
                v = "UNREAD"
            elif not e["one"]:
                v = "TWO TEXTS"
            elif st(e["t"])[0] != "admitted":
                v = "NOT ONE TYPE" if st(e["t"])[0] == "rejected" else "UNSETTLED"
            elif e["tag"] in ("none", "same"):
                v = "PLAIN"
            elif e["tag"] == "all":
                v = "K3"
            elif e["y"] is None or st(e["y"])[0] == "missing":
                v = "UNSETTLED"
            else:
                y = st(e["y"])[0] + ("/" + st(e["y"])[1] if st(e["y"])[1] else "")
                if not e.get("z") or st(e["z"])[0] != "admitted":
                    v = "UNSETTLED"
                    how[
                        "mixed: the hybrid's type is not one with the admitted member's: UNSETTLED"
                    ] += 1
                elif st(e["y"])[0] == "admitted":
                    v = "K3"
                    how["mixed: the hybrid is admitted: K3"] += 1
                elif st(e["y"])[1] == e["kind"]:
                    v = "PLAIN"
                    how[
                        "mixed: the hybrid is refused with the member's own kind: PLAIN"
                    ] += 1
                else:
                    v = "UNSETTLED"
                    how[
                        "mixed: the hybrid is refused with another kind than the member: UNSETTLED"
                    ] += 1
            G[e["g"]].append((v, e["r"], e["kind"], e["tag"], y))
    c = collections.Counter()
    for g, vs in sorted(G.items()):
        w = min((x[0] for x in vs), key=ORDER.index)
        c[w] += 1
        for x in vs:
            rows.append((s, g, w, x[1], x[0], x[2], x[3], x[4]))
            if x[0] == "PLAIN":
                kinds[x[2]] += 1
    print("%-6s %6d " % (s, len(G)) + " ".join("%12d" % c[o] for o in ORDER))
    tot.update(c)
    tot["two"] += len(G)
print("%-6s %6d " % ("SUM", tot["two"]) + " ".join("%12d" % tot[o] for o in ORDER))
for k, v in how.most_common():
    print("   %5d members %s" % (v, k))
print(
    "antt's kinds at the PLAIN members: "
    + ", ".join("%s %d" % kv for kv in kinds.most_common(10))
)
with open(os.path.join(root, "two-%s.tsv" % label), "w") as o:
    for r in rows:
        o.write("\t".join(r) + "\n")
