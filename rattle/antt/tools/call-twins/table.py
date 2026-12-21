#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""table.py PROG OUT.tsv DIR... [-- MORE ARGUMENTS OF 'antt report'...]

Runs 'PROG report' on every .antt under the DIRs, each alone in a scratch project, 16 at a time (JOBS=n). OUT.tsv gets a row a DECLARATION:
file, name, status, the kinds of its refusals, elaboration steps, kernel steps, the kernel's hash of its body,
'panic' where the run printed one, and how many blanks it leaves unsolved (a sketch that leaves one keeps the status
'has-holes', and antt exits 1 on it). A run that gave no report has one row, with the name '-' and its exit status. A
text with a hole is run under --allow-holes. compare.py holds two such tables together."""

import json
import os
import resource
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

sys.dont_write_bytecode = True
try:
    from .twins import project_for
except ImportError:  # run by its path
    from twins import project_for

resource.setrlimit(resource.RLIMIT_AS, (8_000_000_000, 20_000_000_000))
argv = sys.argv[1:]
more = []
if "--" in argv:
    more = argv[argv.index("--") + 1 :]
    argv = argv[: argv.index("--")]
prog, out, roots = argv[0], argv[1], argv[2:]


def one(p):
    with tempfile.TemporaryDirectory() as s:
        raw = open(p, "rb").read()
        open(s + "/Lib.antt", "wb").write(raw)
        open(s + "/antt-project.json", "w", encoding="utf8").write(
            project_for(raw.decode("utf8", "replace"))
        )
        code = "\n".join(
            l
            for l in raw.decode("utf8", "replace").split("\n")
            if not l.lstrip().startswith("--")
        )
        cmd = (
            [
                "nice",
                "-n",
                "19",
                "prlimit",
                "--as=20000000000",
                "timeout",
                "-k",
                "5",
                "120",
                prog,
                "report",
                "--no-cache",
            ]
            + (["--allow-holes"] if "?" in code or "{!" in code else [])
            + more
            + ["Lib.antt"]
        )
        r = subprocess.run(cmd, cwd=s, capture_output=True)
        panic = "panic" if b"panicked at" in r.stderr + r.stdout else ""
        try:
            d = json.loads(r.stdout)
        except Exception:
            return [
                (
                    p,
                    "-",
                    "no report, exit %d" % r.returncode,
                    "",
                    "0",
                    "0",
                    "",
                    panic,
                    "0",
                )
            ]
        rows = []
        for x in d["declarations"]:
            rows.append(
                (
                    p,
                    x["name"],
                    x["status"],
                    "|".join(e["kind"] for e in x["errors"]),
                    str(x["steps"]["elaboration"]),
                    str(x["steps"]["kernel"]),
                    ((x.get("kernel") or {}).get("body_hash") or "")[:16],
                    panic,
                    str(len(x.get("obligations") or [])),
                )
            )
        return rows


files = sorted(
    os.path.join(d, f)
    for root in roots
    for d, _, fs in os.walk(root)
    for f in fs
    if f.endswith(".antt")
)
with ThreadPoolExecutor(int(os.environ.get("JOBS", "16"))) as ex:
    rows = [r for rs in ex.map(one, files) for r in rs]
open(out, "w", encoding="utf8").write("".join("\t".join(r) + "\n" for r in rows))
print(
    "files",
    len(files),
    "rows",
    len(rows),
    "no report",
    sum(1 for r in rows if r[1] == "-"),
    "files with a panic",
    len({r[0] for r in rows if r[7]}),
)
