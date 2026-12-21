#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# sieve_count.py WORK OUTDIR : the sieve's count. Writes OUTDIR/z-out.txt.
import collections
import json
import os
import sys

ROOT = sys.argv[2].rstrip("/") + "/"
R = ROOT + "z/"
meta = json.load(open(ROOT + "z-meta.json"))
H = sys.argv[1].rstrip("/") + "/old/"
M = {m["fid"]: m for m in json.load(open(H + "meta.json"))}
V = {}
bad = 0
pan = 0
for d in sorted(os.listdir(R)):
    p = R + d + "/z.json"
    if not os.path.isfile(p):
        continue
    try:
        j = json.load(open(p))
    except Exception:
        bad += 1
        continue
    if not j.get("declarations"):
        bad += 1
        continue
    if "panicked" in open(R + d + "/z.err", errors="replace").read():
        pan += 1
    for x in j["declarations"]:
        e = (x.get("errors") or [{}])[0]
        V[x["name"].split(".")[-1]] = (
            x["status"],
            e.get("kind", ""),
            (e.get("message") or e.get("text") or "")[:600],
        )
c = collections.Counter()
o = open(ROOT + "z-out.txt", "w")
print("files bad", bad, "panics", pan, "decls", len(V), file=o)
ex = collections.defaultdict(list)
cc = collections.Counter()
for tag, fid, lab, k, v in meta:
    y = V.get("y" + tag, ("missing", "missing"))
    z = V.get("z" + tag, ("missing", "missing", ""))
    m = M[fid]
    sig = [p for p in m["parts"][1:] if p["label"] == lab][0]["sub"][2]
    mirror = sig == "ℕ"
    g = "g%d-%s" % (fid, lab)
    gadm = V.get(g, ("missing",))[0]
    key = ("plain ℕ" if mirror else "exception",)
    if gadm != "admitted":
        c[key + ("instance not admitted here",)] += 1
        continue
    e = V.get("e%d-%s" % (fid, lab), ("missing",))[0]
    c[key + ("open question e: " + e,)] += 1
    if y[0] != "admitted":
        c[key + ("value refused " + y[1],)] += 1
        continue
    c[key + ("value typed",)] += 1
    if z[0] == "admitted":
        c[key + ("canonical AGREE",)] += 1
    else:
        c[key + ("canonical DISAGREE " + z[1],)] += 1
        ex[(z[1], m["fam"], m["goal"], m["form"][1])].append((tag, v, z[2]))
    cc[(m["fam"], m["form"][1], k)] += 1
for k, v in sorted(c.items(), key=str):
    print(k, v, file=o)
print(
    "by kind of disagree",
    collections.Counter({k: len(v) for k, v in ex.items()}).most_common(40),
    file=o,
)
n = 0
for k, v in ex.items():
    for tag, val, msg in v[:2]:
        print("---", k, tag, val, file=o)
        print(msg, file=o)
        n += 1
        if n > 30:
            break
    if n > 30:
        break
# the control
PL = json.load(open(ROOT + "zp-list.json"))
PV = {}
for d in sorted(os.listdir(ROOT + "zp/")):
    if not os.path.isdir(ROOT + "zp/" + d):
        continue
    j = json.load(open(ROOT + "zp/" + d + "/z.json"))
    for x in j.get("declarations", []):
        e = (x.get("errors") or [{}])[0]
        PV[x["name"].split(".")[-1]] = (x["status"], e.get("kind", ""))
for fid, lab, n in PL:
    zs = [t for t in meta if t[1] == fid and t[2] == lab]
    print(
        "PLANT",
        fid,
        lab,
        M[fid]["decl"].replace("\n", " ; "),
        "lines",
        n,
        "e:",
        PV.get("e%d-%s" % (fid, lab)),
        "canonical:",
        collections.Counter(
            (
                PV.get("z" + t[0], ("missing",))[0],
                PV.get("z" + t[0], ("", "missing"))[1],
            )
            for t in zs
        ).most_common(),
        file=o,
    )
o.close()
