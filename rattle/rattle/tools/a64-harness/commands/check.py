# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Harness for backend-a64's Commands.antt and Streams.antt (P1.6), native on arm64 macOS.

    python3 -I check.py WORK [--backend DIR] [--antt EXE]

It copies backend-a64 into WORK (an APFS clone), points its mounts at the repo, and adds a module
`Cases` whose definitions are the machine code of the forms under test (generated here). Until
P1.4's Code.antt and P1.5's A64.antt land, it overlays the stand-ins in ./stand-in (section 3 and 4
of backend-a64/INTERFACES.md, with `into` doing only `number`). `antt nf` gives each case's bytes,
which runcmd.c runs in MAP_JIT memory:

  * sweeps (runcmd move/fill/up/down): either_way against memmove for every count 0..100 and every
    overlap both ways, filling against memset, all_up and all_down against memcpy;
  * whole commands (runcmd dump), with absolute addresses as number words in a fixed arena:
    spread for every size*count <= 33, fill_bytes 0..33, copy 0..64 (moves) and > 64 (all_up),
    move_bytes both ways, store of each width, store_long and branch. The expected arena is
    computed here.

Uses ANTT_CACHE_DIR=WORK/cache unless it is set. Light: one antt check of a few modules, and one
antt nf per case.
"""

import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
ARENA = 0x300000000
ARENA_BYTES = 4096


def arena0():
    return bytearray((i * 37 + 11) & 255 for i in range(ARENA_BYTES))


def run(cmd, **kw):
    return subprocess.run(cmd, check=False, text=True, capture_output=True, **kw)


# ---- cases: (name, antt expression, run arguments, expected arena or None for a sweep)

def cases():
    out = []
    for name, expr, mode in [
        ("either_way", "either_way", "move"),
        ("filling", "filling", "fill"),
        ("all_up", "all_up", "up"),
        ("all_down", "all_down", "down"),
    ]:
        out.append(("s_" + name, expr, mode, None))

    def cmd(name, command, expect):
        out.append(("c_" + name, "command_code no_places (" + command + ")", "dump", expect))

    base = ARENA + 256
    # spread: every size*count <= 33, and some longer ones for words_up and all_up
    pairs = [(s, c) for s in range(1, 34) for c in range(0, 34 // s + 1) if s * c <= 33]
    pairs += [(8, 9), (9, 7), (15, 5), (16, 6), (17, 4), (33, 3), (1, 100), (3, 40)]
    for s, c in pairs:
        a = arena0()
        t = base - ARENA
        for k in range(1, c):
            a[t + k * s:t + (k + 1) * s] = a[t:t + s]
        cmd("spread_%d_%d" % (s, c), "spread (number %d) %d %d" % (base, s, c), a)
    # fill_bytes 0..33 bytes, at a few alignments
    for n in range(0, 34):
        for off in (0, 3):
            a = arena0()
            t = base + off - ARENA
            a[t:t + n] = bytes([0xA5]) * n
            cmd("fill_%d_%d" % (n, off),
                "fill_bytes (number %d) (number 0x12345678A5) (number %d)" % (base + off, n), a)
    # copy: <= 64 through moves, > 64 through all_up; apart
    for n in list(range(0, 65)) + [65, 66, 71, 80, 100, 127, 128, 129, 200]:
        a = arena0()
        to, fr = base + 1 - ARENA, base + 1024 + 5 - ARENA
        a[to:to + n] = a[fr:fr + n]
        cmd("copy_%d" % n, "copy %d (number %d) (number %d)" % (n, to + ARENA, fr + ARENA), a)
    # move_bytes, overlapping both ways and apart
    for n in (0, 1, 7, 15, 16, 17, 31, 32, 33, 100):
        for d in sorted({-n - 1, -17, -9, -1, 0, 1, 8, 9, 16, 17, n + 1}):
            a = arena0()
            fr = base + 64 - ARENA
            to = fr + d
            a[to:to + n] = bytes(a[fr:fr + n])
            cmd("move_%d_%s" % (n, str(d).replace("-", "m")),
                "move_bytes (number %d) (number %d) (number %d)" % (to + ARENA, fr + ARENA, n), a)
    # store of each width, and store_long
    value = 0x8877665544332211
    for w, size in (("Bits8", 1), ("Bits16", 2), ("Bits32", 4), ("Bits64", 8)):
        a = arena0()
        t = base + 3 - ARENA
        a[t:t + size] = value.to_bytes(8, "little")[:size]
        cmd("store_" + w, "store %s (number %d) (number %d)" % (w, t + ARENA, value), a)
    a = arena0()
    t = base + 40 - ARENA
    a[t:t + 16] = (0x0102030405060708).to_bytes(8, "little") + (0xF1F2F3F4F5F6F7F8).to_bytes(8, "little")
    cmd("store_long", "store_long (number %d) (number 0x0102030405060708) (number 0xF1F2F3F4F5F6F7F8)"
        % (t + ARENA), a)
    # branch on a number: nonzero takes the first command, zero the second
    for test, first in ((1, True), (0, False)):
        a = arena0()
        t = base - ARENA
        a[t] = 0x11 if first else 0x22
        a[t + 8] = 0x33
        cmd("branch_%d" % test,
            "branch (number %d) (store Bits8 (number %d) (number 0x11)) "
            "(store Bits8 (number %d) (number 0x22)) ⨾ store Bits8 (number %d) (number 0x33)"
            % (test, t + ARENA, t + ARENA, t + 8 + ARENA), a)
    return out


MODULE_HEAD = """-- Generated by tools/a64-harness/commands/check.py. Scratch only.

from Prim.Native.Nat use ℕ
from Rattle.assembler.specs.Instructions use Bits16, Bits32, Bits64, Bits8
from RattleMiniA64.Code use Code, bytes_of, is_valid
from RattleMiniA64.Commands use command_code, either_way, filling
from RattleMiniA64.Item use Places
from RattleMiniA64.Streams use all_down, all_up
from RattleMiniA64.Words use
    branch, copy, fill_bytes, move_bytes, number, spread, store, store_long, ◌⨾◌
from std.Bool use Bool
from std.List use List
from std.Option use none

abbrev pub out : Code → Bool × List ℕ
out code = (is_valid code, bytes_of code)

abbrev pub no_places : Places
no_places _ = none
"""


def prepare(work, backend):
    copy = os.path.join(work, "backend-a64")
    if os.path.exists(copy):
        shutil.rmtree(copy)
    subprocess.run(["cp", "-cR", backend, copy], check=True)
    project = os.path.join(copy, "antt-project.json")
    text = open(project).read().replace('"../../', '"' + REPO + '/')
    open(project, "w").write(text)
    src = os.path.join(copy, "src")
    stand_ins = []
    if "pub record Place" not in open(os.path.join(src, "Code.antt")).read():
        stand_ins.append("Code.antt")
    if "jump_if_zero" not in open(os.path.join(src, "A64.antt")).read():
        stand_ins.append("A64.antt")
    for f in stand_ins:
        shutil.copy(os.path.join(HERE, "stand-in", f), os.path.join(src, f))
    with open(os.path.join(src, "Lib.antt"), "a") as f:
        f.write("pub mod Cases\n")
    return src, stand_ins


def words_of(output):
    m = re.search(r"\(std\.Bool\.(true|false), (.*)\)\s*$", output.strip(), re.S)
    if not m:
        return None, None
    nums = [int(x) for x in re.findall(r"◌∷◌ (\d+)", m.group(2))]
    if len(nums) % 4:
        return m.group(1) == "true", None
    return m.group(1) == "true", [int.from_bytes(bytes(nums[i:i + 4]), "little")
                                  for i in range(0, len(nums), 4)]


def main():
    args = sys.argv[1:]
    if not args:
        print(__doc__)
        return 2
    work = os.path.abspath(args[0])
    backend = os.path.join(REPO, "bootstrap", "backend-a64")
    antt = os.path.join(REPO, "build", "cargo-mac", "release", "antt")
    if "--backend" in args:
        backend = os.path.abspath(args[args.index("--backend") + 1])
    if "--antt" in args:
        antt = args[args.index("--antt") + 1]
    os.makedirs(work, exist_ok=True)
    env = dict(os.environ)
    env.setdefault("ANTT_CACHE_DIR", os.path.join(work, "cache"))
    src, stand_ins = prepare(work, backend)
    print("stand-ins used:", ", ".join(stand_ins) or "none")
    all_cases = cases()
    with open(os.path.join(src, "Cases.antt"), "w") as f:
        f.write(MODULE_HEAD)
        for name, expr, _, _ in all_cases:
            f.write("\nabbrev pub %s : Bool × List ℕ\n%s = out (%s)\n" % (name, name, expr))
    r = run([antt, "check", "-j", "2", os.path.join(src, "Cases.antt")], env=env)
    print(r.stdout.strip().splitlines()[-1] if r.stdout.strip() else "", r.stderr.strip()[-2000:])
    if r.returncode != 0:
        print("antt check of Cases.antt failed")
        return 1
    for f in ("Commands.antt", "Streams.antt"):
        r = run([antt, "check", "-j", "2", os.path.join(src, f)], env=env)
        print("antt check %s: exit %d" % (f, r.returncode))
        if r.returncode != 0:
            print(r.stdout[-3000:], r.stderr[-3000:])
            return 1
    runner = os.path.join(work, "runcmd")
    r = run(["clang", "-arch", "arm64", "-O2", "-Wall", "-Werror", "-o", runner,
             os.path.join(HERE, "runcmd.c")])
    if r.returncode != 0:
        print(r.stderr)
        return 1
    words_dir = os.path.join(work, "words")
    os.makedirs(words_dir, exist_ok=True)
    failed = 0
    dumps = 0
    for name, _, mode, expect in all_cases:
        r = run([antt, "nf", os.path.join(src, "Cases.antt"), name], env=env)
        valid, words = words_of(r.stdout)
        if words is None or not valid:
            print("FAIL %s: not valid code (%s)" % (name, r.stdout[-300:] + r.stderr[-300:]))
            failed += 1
            continue
        path = os.path.join(words_dir, name + ".words")
        with open(path, "w") as f:
            f.write("".join("%08x\n" % w for w in words))
        if expect is None:
            r = run([runner, mode, path])
            print("%s (%d words): %s" % (name, len(words), (r.stdout + r.stderr).strip()))
            failed += r.returncode != 0
            continue
        r = run([runner, "dump", path])
        dumps += 1
        got = bytes.fromhex("".join(r.stdout.split())) if r.returncode == 0 else b""
        if got != bytes(expect):
            failed += 1
            diff = next((i for i in range(min(len(got), ARENA_BYTES)) if got[i] != expect[i]), -1)
            print("FAIL %s (%d words): exit %d, first difference at arena byte %d %s"
                  % (name, len(words), r.returncode, diff, r.stderr.strip()[-300:]))
    print("dump cases: %d run, failures so far %d" % (dumps, failed))
    print("RESULT: %s" % ("all passed" if failed == 0 else "%d failed" % failed))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
