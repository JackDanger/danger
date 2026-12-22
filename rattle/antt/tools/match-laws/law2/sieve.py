#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# sieve.py WORK LABEL OUTDIR : more questions about the failures that sort.py excused in the set old under WORK.
# WHY: the sorter's X14 label goes by the KIND OF σ ALONE, so a fault at such a σ is hidden from the score. This asks what 1.4 does not excuse.
# For every TERM failure under LABEL in the V grid (set old) that the sorter put under X14: questions at CANONICAL arguments: the instance and the base at σ, both at a closed value of the scrutinee
# (own binders stay open). 1.4 allows M′ ≢ M[σ] at an OPEN scrutinee; at a constructor the two must agree, whatever the step. Beside each failing label, its mirror at oA := ℕ, as a control.
# Writes set OUTDIR/z/<folder>/Lib.antt with only the units of the chosen families, and z-meta.json.
import collections
import json
import os
import random
import re
import sys

H = sys.argv[1].rstrip("/") + "/"
W = "old"
L = sys.argv[2]
ROOT = sys.argv[3].rstrip("/") + "/"
OUT = ROOT + "z/"
meta = {m["fid"]: m for m in json.load(open(H + W + "/meta.json"))}
rows = [l.rstrip("\n").split("\t") for l in open(H + W + "/fails-" + L + ".tsv")]
want = collections.defaultdict(set)
for r in rows:
    if r[0] == "TERM" and r[1].startswith("X14"):
        want[int(r[4])].add(r[5])
for fid, ls in list(want.items()):
    for p in meta[fid]["parts"][1:]:
        if p["sub"][0] == "oA" and p["sub"][2] == "ℕ":
            ls.add(p["label"])
print("families", len(want), "labels", sum(len(v) for v in want.values()))


def split_top(s, sep):
    out = []
    d = 0
    cur = ""
    i = 0
    while i < len(s):
        c = s[i]
        if c in "([{":
            d += 1
        if c in ")]}":
            d -= 1
        if d == 0 and s.startswith(sep, i):
            out.append(cur)
            cur = ""
            i += len(sep)
            continue
        cur += c
        i += 1
    out.append(cur)
    return out


def args_of(st):
    return [a for a in split_top(st, " ") if a]


def values(f, st):
    a = args_of(st)
    a[0]
    fam = f["fam"]
    if fam == "A":
        i = a[2]
        z = lambda n: "aV0 %s %s" % (i, n)
        return [
            z("zero"),
            z("(suc zero)"),
            "aV1 %s (%s)" % (i, z("zero")),
            "aV1 %s (%s)" % (i, z("(suc zero)")),
            "aV1 %s (aV1 %s (%s))" % (i, i, z("zero")),
        ]
    if fam == "B":
        i, k = a[2], a[3]
        z = lambda n: "bV0 %s %s %s" % (i, k, n)
        return [
            z("zero"),
            z("(suc zero)"),
            "bV1 %s %s (%s)" % (i, k, z("zero")),
            "bV1 %s %s (%s)" % (i, k, z("(suc zero)")),
            "bV1 %s %s (bV1 %s %s (%s))" % (i, k, i, k, z("zero")),
        ]
    if fam == "Bd":
        i, k = a[2], a[3]
        return [
            "bdV0 %s %s zero" % (i, k),
            "bdV0 %s %s (suc zero)" % (i, k),
            "bdV1 %s" % i,
        ]
    if fam == "C":
        p, i = a[2], a[3]
        z = lambda n: "cV0 %s %s" % (i, n)
        return [
            z("zero"),
            z("(suc zero)"),
            "cV1 %s (%s)" % (i, z("zero")),
            "cV1 %s (%s)" % (i, z("(suc zero)")),
            "cV1 %s (cV1 %s (%s))" % (i, i, z("zero")),
        ]
    if fam == "Cd":
        p, i = a[2], a[3]
        return ["cdV0 %s zero" % i, "cdV0 %s (suc zero)" % i, "cdV1 (hV %s)" % p]
    if fam == "D":
        p = a[2]
        h = "dV0 (hV %s)" % p
        return [
            h,
            "dV1 (aV0 %s zero) (%s)" % (p, h),
            "dV1 (aV0 %s (suc zero)) (%s)" % (p, h),
            "dV1 (aV1 %s (aV0 %s zero)) (%s)" % (p, p, h),
            "dV1 (aV1 %s (aV1 %s (aV0 %s zero))) (%s)" % (p, p, p, h),
            "dV1 (aV0 %s zero) (dV1 (aV0 %s zero) (%s))" % (p, p, h),
        ]
    return []


by = collections.defaultdict(list)
for fid in want:
    by[meta[fid]["folder"]].append(fid)
units = {}
cnt = collections.Counter()
files = {}
EL = re.compile(r"^  e(\d+)-(\S+) : IdR \((.*)\) (g\d+-\S+) \((g\d+-b .*)\)$")
BLOCK = ("module _ ", "mod _ ")
zmeta = []
for folder, fids in sorted(by.items()):
    txt = open(H + W + "/e/" + folder + "/Lib.antt").read().split("\n")
    first = next(i for i, l in enumerate(txt) if l.startswith(BLOCK))
    # the head ends at the first line of the first family; 'abbrev x…' of a D instance may stand above it, so cut back to the last blank before
    pre = txt[:first]
    us = []
    cur = []
    inb = False
    for l in txt[first:]:
        if l.startswith(BLOCK):
            if inb:
                us.append(cur)
                cur = []
            inb = True
            cur.append(l)
        elif inb and l and not l.startswith(" "):
            us.append(cur)
            cur = [l]
            inb = False
        else:
            cur.append(l)
    us.append(cur)
    files[folder] = (pre, us)
out_units = collections.defaultdict(list)
NAME = re.compile(r"\b[ghecqx](\d+)-(\S+)")
for folder, (pre, us) in files.items():
    keep = []
    for u in us:
        t = "\n".join(u)
        m = re.search(r"^  abbrev g(\d+)-(\S+) :", t, re.M)
        if not m:
            continue
        fid = int(m.group(1))
        lab = m.group(2)
        if fid not in want:
            continue
        if lab == "b" or lab in want[fid]:
            res = []
            for l in u:
                res.append(l)
                if lab != "b" and l.startswith("  q%d-%s = rfl0" % (fid, lab)):
                    em = [x for x in u if x.startswith("  e%d-%s : " % (fid, lab))][0]
                    mm = EL.match(em)
                    if not mm:
                        cnt["no e-line parse"] += 1
                        continue
                    T, gi, gb = mm.group(3), mm.group(4), mm.group(5)
                    parts = split_top(T, " → ")
                    binders = ""
                    if (
                        parts[0].startswith("(")
                        and " : " in parts[0].split(")")[0]
                        and len(parts) > 2
                        and not re.match(r"^\w+V ", parts[0])
                    ):
                        binders = parts[0]
                        parts = parts[1:]
                    ST = parts[0]
                    Gt = " → ".join(parts[1:])
                    names = " ".join(
                        b[1:].split(" : ")[0] for b in split_top(binders, " ") if b
                    )
                    dimarg = ""
                    if Gt.startswith("(j3 : 𝕀)"):
                        Gt = "S1"
                        dimarg = " 1"
                    vs = values(meta[fid], ST)
                    for k, v in enumerate(vs):
                        tag = "%d-%s-%d" % (fid, lab, k)
                        sp = (" " + names) if names else ""
                        bt = (binders + " → ") if binders else ""
                        lam = ("λ %s. " % names) if names else ""
                        res.append("  y%s : %s%s" % (tag, bt, ST))
                        res.append("  y%s = %s%s" % (tag, lam, v))
                        res.append(
                            "  z%s : %sIdR (%s) (%s%s (%s)%s) ((%s)%s (%s)%s)"
                            % (tag, bt, Gt, gi, sp, v, dimarg, gb, sp, v, dimarg)
                        )
                        res.append("  z%s = %srfl0" % (tag, lam))
                        cnt["questions"] += 1
                        zmeta.append((tag, fid, lab, k, v))
            keep.append("\n".join(res))
    # group into files of at most 40 families' worth
    out_units[folder] = (pre, keep)
n = 0
for folder, (pre, keep) in out_units.items():
    d = OUT + folder
    os.makedirs(d, exist_ok=True)
    open(d + "/Lib.antt", "w").write("\n".join(pre) + "\n" + "\n".join(keep) + "\n")
    open(d + "/antt-project.json", "w").write('{"name":"scratch","src":"."}')
    n += 1
json.dump(zmeta, open(ROOT + "z-meta.json", "w"), ensure_ascii=False)
# the control on the sieve: a planted body in six instances at an exception, in a copy: the open question stays X14 by its tag; the canonical questions must say no
import shutil

P = ROOT + "zp/"  # (a folder of this run's own: nothing is removed)
rng = random.Random(5)
ex = [
    (fid, lab)
    for fid, ls in want.items()
    for lab in ls
    if [p for p in meta[fid]["parts"][1:] if p["label"] == lab][0]["sub"][2] != "ℕ"
    and meta[fid]["goal"] == "c"
    and ("= zero" in meta[fid]["decl"] or "↦ zero" in meta[fid]["decl"])
]
ex.sort()
pick = rng.sample(ex, 9)
pl = []
for fid, lab in pick:
    fo = meta[fid]["folder"]
    d = P + fo
    if not os.path.isdir(d):
        shutil.copytree(OUT + fo, d)
    ls = open(d + "/Lib.antt").read().split("\n")
    n = 0
    for i, l in enumerate(ls):
        if re.match(r"^  [gi]%d-%s (.* )?= " % (fid, re.escape(lab)), l):
            nl = l.replace(" = zero", " = suc zero").replace("↦ zero", "↦ suc zero", 1)
            if nl != l:
                n += 1
                ls[i] = nl
    open(d + "/Lib.antt", "w").write("\n".join(ls))
    pl.append((fid, lab, n))
json.dump(pl, open(ROOT + "zp-list.json", "w"))
print("planted", pl)
print("folders", n, dict(cnt))
