#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# sort.py OUT LABEL [show] : LAW 2's SCORE for one way of running antt (LABEL: what run.py wrote in OUT/v and OUT/e). Writes OUT/score-LABEL.txt (printed too) and OUT/fails-LABEL.tsv (a row a failure).
# For every family whose BASE is admitted, and every instance whose witness of σ is admitted (else VOID):
#   VERDICT  is the instance admitted?                                     (set v)
#   TERM     'the instance ≡ the base at σ' by rfl0 at open arguments      (set e; asked only where both are admitted there and both controls pass, else NOT ASKED, by reason)
# Each failure is SORTED, by the generator's tags and antt's error kind, first that applies:
#   BIDIR     by text only, kind CannotInfer: the bidirectional rules' refusal of a term put by text; outside the law (1.3)
#   NOLAW     section 1.5: σ makes a face of Γ false
#   X14-face / X14-call / X14-later / X14-plain    the exception of 1.4: σ gives an equation's type one element or makes it a record; the place that the family was built for. A VERDICT under 'plain' is a BUG.
#   K3        beneath a formal hcom, box, cap, V, vin, vproj WHERE A WITNESS IS WANTED (it spells a variable that a step removes): not claimed until the witness has those arms (1.3). No family is so tagged today: an hcom over Γ alone is no excuse
#   BODY      a body with a blank, refused with a kind of the metavariable unifier's (1.5)
#   BUG       none of these: the law fails
import collections
import json
import os
import sys

OUT, L = sys.argv[1], sys.argv[2]
show = len(sys.argv) > 3
meta = json.load(open(OUT + "/meta.json"))


def load(k):
    V = {}
    bad = 0
    pan = 0
    R = os.path.join(OUT, k)
    for d in sorted(os.listdir(R)):
        if not os.path.isdir(os.path.join(R, d)):
            continue  # run.py's way-LABEL.txt lies beside the folders
        try:
            j = json.load(open(os.path.join(R, d, L + ".json")))
        except Exception:
            bad += 1
            continue
        if not j.get("declarations"):
            bad += 1
            continue  # a file that does not parse gives a report with no declaration: it is LOST, as a missing report is
        if "panicked" in open(os.path.join(R, d, L + ".err"), errors="replace").read():
            pan += 1
        for x in j["declarations"]:
            e = (x.get("errors") or [{}])[0]
            V[x["name"].split(".")[-1]] = (
                x["status"],
                e.get("kind", ""),
                (e.get("message") or e.get("text") or "")[:160]
                .replace("\n", " ")
                .replace("\t", " "),
            )
    return V, bad, pan


V, badv, panv = load("v")
E, bade, pane = load("e")
ok = lambda T, n: T.get(n, ("missing",))[0] == "admitted"
META_KINDS = {
    "CannotInfer",
    "UnsolvedMeta",
    "Unsolved",
    "Undetermined",
    "UndeterminedImplicit",
    "BlankNotDetermined",
}


def sort_of(f, p, kind, verdict=False):
    t = p["tag"]
    way = p["sub"][3]
    if way == "t" and kind == "CannotInfer":
        return "BIDIR"
    if t.get("nolaw"):
        return "NOLAW"
    if t.get("x14"):
        return (
            "BUG" if verdict and t["x14"] == "plain" else "X14-" + t["x14"]
        )  # 1.4 lets a VERDICT fall in its three places only
    if t.get("k3"):
        return "K3"  # NO FAMILY HAS THIS TAG TODAY: every hcom of the grids (fills M, L) spells only Γ, which no step removes, so no witness is wanted and THE LAW IS OWED
    if f["blank"] and kind in META_KINDS:
        return "BODY"
    return "BUG"


C = collections.Counter()
by = collections.defaultdict(collections.Counter)
fails = []
famhit = collections.defaultdict(set)
ex = {}
form = lambda f: {"c": "clauses", "l": "local", "t": "tail"}[f["form"][0]]
per = collections.defaultdict(
    collections.Counter
)  # by family: instances admitted, void, terms asked, terms not asked
for f in meta:
    fid = f["fid"]
    g = f["gap"]
    b = "g%d-b" % fid
    C["families"] += 1
    by[g]["families"] += 1
    if not ok(V, b):
        C["base refused"] += 1
        by[g]["base refused"] += 1
        by[g]["  base refused: " + V.get(b, ("missing", "missing"))[1]] += 1
        continue
    C["bases"] += 1
    by[g]["bases"] += 1
    by[(g, form(f))]["bases"] += 1
    if ok(V, b) != ok(E, b):
        C["base: 'abbrev' moves the verdict"] += 1
    for p in f["parts"][1:]:
        lab = p["label"]
        n = "g%d-%s" % (fid, lab)
        w = "w%d-%s" % (fid, lab)
        x = "x%d-%s" % (fid, lab)
        C["instances"] += 1
        by[g]["instances"] += 1
        if (w in V and not ok(V, w)) or (x in V and not ok(V, x)):
            C["void"] += 1
            by[g]["void"] += 1
            per[fid]["void"] += 1
            continue
        if not ok(V, n):
            st, kind, msg = V.get(n, ("missing", "missing", ""))
            s = sort_of(f, p, kind, True)
            C["VERDICT " + s] += 1
            by[g]["VERDICT " + s] += 1
            famhit[("VERDICT", s)].add(fid)
            famhit[("VERDICT", s, g)].add(fid)
            famhit[("VERDICT", s, g, form(f))].add(fid)
            fails.append(
                (
                    "VERDICT",
                    s,
                    g,
                    form(f),
                    fid,
                    lab,
                    f.get("name")
                    or "%s%s:%s:%s:%s%s"
                    % (
                        f["fam"],
                        f["s"],
                        f["fill"],
                        f["goal"],
                        f["form"],
                        f.get("prefix", ""),
                    ),
                    p["sub"][0],
                    p["sub"][2],
                    kind,
                    msg,
                )
            )
            continue
        C["admitted"] += 1
        by[g]["admitted"] += 1
        per[fid]["adm"] += 1
        e, c, q = ("%s%d-%s" % (k, fid, lab) for k in "ecq")
        if ok(E, n) != True:
            C["instance: 'abbrev' moves the verdict"] += 1
        if not (ok(E, b) and ok(E, n)):
            C["TERM not asked: a side is not admitted as abbrev"] += 1
            per[fid]["unasked"] += 1
            continue
        if not (ok(E, c) and ok(E, q)):
            C[
                "TERM not asked: a control fails (%s)"
                % (E.get(c, ("", "missing"))[1] or E.get(q, ("", "missing"))[1])
            ] += 1
            by[g]["term not asked"] += 1
            per[fid]["unasked"] += 1
            continue
        st, kind, msg = E.get(e, ("missing", "missing", ""))
        if not ok(E, e) and kind != "TypeMismatch":
            C["TERM not decided: the question is refused with kind %s" % kind] += 1
            per[fid]["unasked"] += 1
            continue  # a limit, say: no word on the terms
        C["terms asked"] += 1
        by[g]["terms asked"] += 1
        per[fid]["asked"] += 1
        if ok(E, e):
            C["terms convert"] += 1
            continue
        s = sort_of(f, p, "")
        C["TERM " + s] += 1
        by[g]["TERM " + s] += 1
        famhit[("TERM", s)].add(fid)
        famhit[("TERM", s, g)].add(fid)
        famhit[("TERM", s, g, form(f))].add(fid)
        fails.append(
            (
                "TERM",
                s,
                g,
                form(f),
                fid,
                lab,
                f.get("name")
                or "%s%s:%s:%s:%s%s"
                % (
                    f["fam"],
                    f["s"],
                    f["fill"],
                    f["goal"],
                    f["form"],
                    f.get("prefix", ""),
                ),
                p["sub"][0],
                p["sub"][2],
                kind,
                msg,
            )
        )
with open("%s/fails-%s.tsv" % (OUT, L), "w") as o:
    for r in fails:
        o.write("\t".join(str(x) for x in r) + "\n")
# one row a family, for cmp2.py
fv = collections.defaultdict(set)
ft = collections.defaultdict(set)
for r in fails:
    (fv if r[0] == "VERDICT" else ft)[r[4]].add(r[1])
with open("%s/fam-%s.tsv" % (OUT, L), "w") as o:
    for f in meta:
        b = V.get("g%d-b" % f["fid"], ("missing", "missing"))
        o.write(
            "\t".join(
                [
                    str(f["fid"]),
                    f["gap"],
                    form(f),
                    b[0] + ("/" + b[1] if b[1] else ""),
                    ",".join(sorted(fv[f["fid"]])) or "-",
                    ",".join(sorted(ft[f["fid"]])) or "-",
                ]
                + [str(per[f["fid"]][k]) for k in ("adm", "void", "asked", "unasked")]
            )
            + "\n"
        )
open("%s/lost-%s.txt" % (OUT, L), "w").write("%d %d\n" % (badv, bade))
P = []
P.append(
    "LAW 2, way %s, set %s: files without a report: v %d, e %d; files with a panic: v %d, e %d"
    % (L, OUT, badv, bade, panv, pane)
)
for k in [
    "families",
    "base refused",
    "bases",
    "instances",
    "void",
    "admitted",
    "terms asked",
    "terms convert",
]:
    P.append("%-16s %7d" % (k, C[k]))
for k in sorted(C):
    if k.startswith(("TERM not", "base:", "instance:")):
        P.append("   %s: %d" % (k, C[k]))
for k in "ve":
    try:
        P.append(
            "   the way, set %s: %s"
            % (
                k,
                " | ".join(
                    open("%s/%s/way-%s.txt" % (OUT, k, L)).read().split("\n")[:3]
                ),
            )
        )
    except Exception:
        P.append("   the way, set %s: not recorded" % k)
P.append("FAILURES, sorted: instances (families)")
for h in ("VERDICT", "TERM"):
    for s in (
        "BUG",
        "X14-face",
        "X14-call",
        "X14-later",
        "X14-plain",
        "K3",
        "NOLAW",
        "BODY",
        "BIDIR",
    ):
        if C[h + " " + s]:
            P.append(
                "   %-8s %-10s %7d (%d)" % (h, s, C[h + " " + s], len(famhit[(h, s)]))
            )
anyb = famhit[("VERDICT", "BUG")] | famhit[("TERM", "BUG")]
if badv or bade:
    P.append(
        "NO SCORE: %d files of set v and %d of set e gave no report or an empty one: what follows counts only what was seen"
        % (badv, bade)
    )
P.append(
    "THE SCORE: of %d admitted bases, %d fail the law outside every exception (BUG): %d by a verdict, %d by a term alone"
    % (
        C["bases"],
        len(anyb),
        len(famhit[("VERDICT", "BUG")]),
        len(anyb - famhit[("VERDICT", "BUG")]),
    )
)
hc = {f["fid"] for f in meta if any(c in "ML" for c in f.get("fill", ""))}
P.append(
    "   (of them %d have a formal hcom over Γ in the matched type: in the score: no witness is wanted there)"
    % len(anyb & hc)
)
P.append(
    "BY GAP: families / bases / instances / admitted / terms asked | families with a BUG: verdict, term | within the exception: verdict, term"
)
for g in [g for g in by if isinstance(g, str)]:
    x = lambda h: len(
        set().union(
            *[
                famhit[(h, s, g)]  # noqa: B023
                for s in ("X14-face", "X14-call", "X14-later", "X14-plain")
            ]
        )
    )
    P.append(
        "   %-6s %6d / %6d / %7d / %7d / %7d | %5d, %5d | %4d, %4d"
        % (
            g,
            by[g]["families"],
            by[g]["bases"],
            by[g]["instances"],
            by[g]["admitted"],
            by[g]["terms asked"],
            len(famhit[("VERDICT", "BUG", g)]),
            len(famhit[("TERM", "BUG", g)]),
            x("VERDICT"),
            x("TERM"),
        )
    )
    P.append(
        "          by form, BUG families of bases: "
        + "; ".join(
            "%s verdict %d, term %d of %d"
            % (
                fm,
                len(famhit[("VERDICT", "BUG", g, fm)]),
                len(famhit[("TERM", "BUG", g, fm)]),
                by[(g, fm)]["bases"],
            )
            for fm in ("clauses", "local", "tail")
        )
    )
    br = {k.strip()[14:]: v for k, v in by[g].items() if k.startswith("  base refused")}
    if br:
        P.append(
            "          bases refused: "
            + ", ".join(
                "%s %d" % kv for kv in sorted(br.items(), key=lambda kv: -kv[1])[:7]
            )
        )
P.append(
    "antt's KINDS at the failures: "
    + ", ".join(
        "%s/%s/%s %d" % (*k, v)
        for k, v in collections.Counter((r[0], r[1], r[9]) for r in fails).most_common(
            24
        )
    )
)
# the shortest family of each kind of failure, with its text
D = {f["fid"]: f for f in meta}
grp = collections.defaultdict(list)
for r in fails:
    grp[(r[0], r[1], r[2], r[3], r[9])].append(r)
P.append(
    "THE SHORTEST TEXT OF EACH KIND OF FAILURE (half, sort, gap, form, antt's kind: instances, families):"
)
for k, rs in sorted(
    grp.items(), key=lambda kv: (kv[0][1] != "BUG", kv[0][0], -len(kv[1]))
):
    r = min(rs, key=lambda r: (len(D[r[4]]["decl"]), len(r[8])))
    P.append(
        "-- %s %s %s %s %s: %d, %d; by what is put: %s"
        % (
            *k,
            len(rs),
            len({x[4] for x in rs}),
            ", ".join(
                "%s:=%s %d" % (a, b, n)
                for (a, b), n in collections.Counter(
                    (x[7], x[8]) for x in rs
                ).most_common(6)
            ),
        )
    )
    P.append("   " + D[r[4]]["decl"].replace("@", "g").replace("\n", "\n   "))
    P.append(
        "   at %s := %s (family %d, %s): %s" % (r[7], r[8], r[4], r[5], r[10][:150])
    )
open("%s/score-%s.txt" % (OUT, L), "w").write("\n".join(P) + "\n")
print("\n".join(P))
