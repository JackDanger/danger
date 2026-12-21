#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# run.py DIR LABEL BIN [VAR=VAL ...] : 'antt report --no-cache Lib.antt' in every folder under DIR (a set: OUT/v or OUT/e), LABEL.json and LABEL.err beside each text.
# A WAY OF RUNNING antt is the program and the variables. 16 at a time, each under nice 19, ulimit -v 12 GB, timeout 900 s.
import collections
import concurrent.futures as cf
import os
import subprocess
import sys
import time

R, label, B = sys.argv[1:4]
env = dict(os.environ)
env.update(a.split("=", 1) for a in sys.argv[4:])
dirs = [
    os.path.join(R, d)
    for d in sorted(os.listdir(R))
    if os.path.isdir(os.path.join(R, d))
]


def one(d):
    t = time.time()
    with (
        open(os.path.join(d, label + ".json"), "w") as o,
        open(os.path.join(d, label + ".err"), "w") as e,
    ):
        try:
            rc = subprocess.run(
                [
                    "bash",
                    "-c",
                    "ulimit -v 12000000; exec nice -n 19 timeout 900 %s report --no-cache Lib.antt"
                    % B,
                ],
                stdout=o,
                stderr=e,
                cwd=d,
                env=env,
            ).returncode
        except Exception as ex:
            rc = str(ex)
    return rc, time.time() - t


# THE WAY IS WRITTEN DOWN beside the set, so that cmp2.py can say which two ways it compares, and refuse two sets of texts that differ
import hashlib

sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()[:16]
texts = hashlib.sha256(
    "".join(sha(os.path.join(d, "Lib.antt")) for d in dirs).encode()
).hexdigest()[:16]
open(os.path.join(R, "way-%s.txt" % label), "w").write(
    "program %s %s\nvariables %s\ntexts %s\n"
    % (B, sha(B), " ".join(sys.argv[4:]) or "(none)", texts)
)
c = collections.Counter()
T = time.time()
mx = 0
with cf.ThreadPoolExecutor(int(os.environ.get("RJ", "16"))) as ex:
    for rc, t in ex.map(one, dirs):
        c[rc] += 1
        mx = max(mx, t)
print(
    "run",
    R,
    label,
    "folders",
    len(dirs),
    "exit codes",
    dict(c),
    "wall %.0fs longest %.0fs" % (time.time() - T, mx),
)
