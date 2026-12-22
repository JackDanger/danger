#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Measure the language server analyzing many documents in one session — the one long-lived,
many-file process, where a pool of threads made once serves every analysis (docs/parallelism.md,
stage two). Opens every .core.antt file under the given roots as a
document, one after another, waiting for each one's diagnostics before opening the next (what an
editor session re-checking files looks like from the server's side), and reports the total and
per-document times. Compare runs under different CPU affinities: the server sizes its pool from
the parallelism available to the process, so `taskset -c 0` gives the single-threaded server.

    python3 bench/workload/measure_lsp.py BIN [--runs 5] [ROOT …]    (default roots: fixtures, bench)
"""

import argparse
import json
import statistics
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent


def send(p, msg: dict) -> None:
    body = json.dumps(msg).encode()
    p.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode() + body)
    p.stdin.flush()


def recv(p) -> dict:
    n = None
    while True:
        line = p.stdout.readline()
        if not line:
            sys.exit("server closed its output")
        line = line.strip()
        if not line:
            break
        k, _, v = line.partition(b":")
        if k.lower() == b"content-length":
            n = int(v)
    return json.loads(p.stdout.read(n))


def session(bin_: str, files: list[Path]) -> tuple[float, list[float]]:
    p = subprocess.Popen(
        [bin_, "lsp"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
    )
    send(
        p,
        {
            "jsonrpc": "2.0",
            "id": 0,
            "method": "initialize",
            "params": {"capabilities": {}},
        },
    )
    while recv(p).get("id") != 0:
        pass
    send(p, {"jsonrpc": "2.0", "method": "initialized", "params": {}})
    per: list[float] = []
    t_all = time.perf_counter()
    for i, f in enumerate(files):
        t0 = time.perf_counter()
        uri = f"file://{f}"
        send(
            p,
            {
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": {
                        "uri": uri,
                        "languageId": "antt",
                        "version": 1,
                        "text": f.read_text(encoding="utf-8"),
                    }
                },
            },
        )
        while True:
            m = recv(p)
            if (
                m.get("method") == "textDocument/publishDiagnostics"
                and m["params"]["uri"] == uri
            ):
                break
        per.append((time.perf_counter() - t0) * 1e3)
    total = (time.perf_counter() - t_all) * 1e3
    send(p, {"jsonrpc": "2.0", "id": 1, "method": "shutdown", "params": None})
    while recv(p).get("id") != 1:
        pass
    send(p, {"jsonrpc": "2.0", "method": "exit", "params": None})
    p.stdin.close()
    p.wait(timeout=30)
    return total, per


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("bin")
    ap.add_argument("roots", nargs="*", default=["fixtures", "bench"])
    ap.add_argument("--runs", type=int, default=5)
    a = ap.parse_args()
    files = sorted(
        f.resolve()
        for r in a.roots
        for f in (ROOT / r).rglob("*.core.antt")
        if f.is_file()
    )
    totals, pers = [], []
    for _ in range(a.runs):
        total, per = session(a.bin, files)
        totals.append(total)
        pers.append(per)
    med_per = [statistics.median(col) for col in zip(*pers, strict=True)]
    print(
        f"{len(files)} documents, {a.runs} sessions: total {statistics.median(totals):.1f} ms "
        f"(min {min(totals):.1f}, max {max(totals):.1f}); per document median "
        f"{statistics.median(med_per):.2f} ms, p90 {sorted(med_per)[int(len(med_per) * 0.9)]:.2f} ms, "
        f"max {max(med_per):.1f} ms ({files[med_per.index(max(med_per))].name})"
    )


if __name__ == "__main__":
    main()
