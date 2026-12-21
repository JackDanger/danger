#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""run.py ROOT SET[,SET...] LABEL BIN [VAR=VAL ...]: one way of running antt over one set (or several, in one pool).

A way of running antt is a binary and a list of VAR=VALUE. In each folder of ROOT/SET it runs
'BIN report --no-cache Lib.antt' and leaves LABEL.json and LABEL.err beside the text.
Prints one line a set: folders and exit codes; never a message. Largest texts first.
JOBS (default 8): 8 x 'ulimit -v 12000000' stays under 100 GB. LIMIT (default 1500): seconds for one folder.
Writes ROOT/run-LABEL.log: one line a folder, and beside each set way-LABEL.json: the program's path and sha256, the variables, a sum of the texts.
RECORD_ONLY=1 writes those and runs nothing (for reports that were run before).
"""

import collections
import concurrent.futures as cf
import hashlib
import json
import os
import subprocess
import sys
import time

ROOT, SETS, LABEL, BIN = sys.argv[1:5]
VARS = dict(a.split("=", 1) for a in sys.argv[5:])
JOBS = int(os.environ.get("JOBS", "8"))
LIMIT = int(os.environ.get("LIMIT", "1500"))
dirs = []
for s in SETS.split(","):
    R = os.path.join(ROOT, s)
    dirs += [
        (s, os.path.join(R, d))
        for d in sorted(os.listdir(R))
        if os.path.isfile(os.path.join(R, d, "Lib.antt"))
    ]
dirs.sort(key=lambda x: -os.path.getsize(os.path.join(x[1], "Lib.antt")))


def sha(f):
    h = hashlib.sha256()
    with open(f, "rb") as o:
        for b in iter(lambda: o.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


prog = sha(BIN)
for s in SETS.split(","):
    h = hashlib.sha256()
    for t, d in sorted(x for x in dirs if x[0] == s):
        h.update(
            os.path.basename(d).encode()
            + b" "
            + sha(os.path.join(d, "Lib.antt")).encode()
            + b"\n"
        )
    json.dump(
        {"bin": BIN, "sha256": prog, "vars": VARS, "texts": h.hexdigest()},
        open(os.path.join(ROOT, s, "way-%s.json" % LABEL), "w"),
    )
if os.environ.get("RECORD_ONLY"):
    sys.exit(0)


def one(x):
    s, d = x
    env = dict(os.environ)
    env.update(VARS)
    t = time.time()
    with (
        open(os.path.join(d, LABEL + ".json"), "w") as o,
        open(os.path.join(d, LABEL + ".err"), "w") as e,
    ):
        cmd = (
            "ulimit -v 12000000; exec nice -n 19 timeout %d %s report --no-cache Lib.antt"
            % (LIMIT, BIN)
        )
        rc = subprocess.run(
            ["bash", "-c", cmd], stdout=o, stderr=e, cwd=d, env=env
        ).returncode
    return s, d, rc, time.time() - t


rcs = collections.defaultdict(collections.Counter)
with (
    cf.ThreadPoolExecutor(JOBS) as ex,
    open(os.path.join(ROOT, "run-%s.log" % LABEL), "a") as log,
):
    for s, d, rc, t in ex.map(one, dirs):
        rcs[s][rc] += 1
        log.write("%s %s rc %s %.0fs\n" % (s, os.path.basename(d), rc, t))
for s in SETS.split(","):
    print(s, LABEL, "folders", sum(rcs[s].values()), "exit codes", dict(rcs[s]))
