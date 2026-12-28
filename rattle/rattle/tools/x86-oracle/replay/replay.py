#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Replays the x86 oracle's vectors against the A64 lowering, natively.

For each vector in ../vectors/*.jsonl this asks the harness (harness.c, built by run.sh) to lower the
instruction with lower.c (the C twin of compiler/backend/arm64/assembler/src/encode.rt) from each flags
state that can stand for the vector's input flags, run the words in a MAP_JIT page, and read back the
registers, NZCV, the scratch-free sentinels and every condition the tracker allows afterwards. It then
compares:

  * all sixteen x86 registers with the vector's result (rsp is sp);
  * the x86 flags that the tracker state after the words keeps live (see LIVE below), decoded from
    NZCV, wherever the vector defines them;
  * every condition read back through flags_condition + cset, wherever the vector defines the flags
    the condition needs;
  * that no unmapped A64 register changed (x16/x17 are the lowering's scratch).

It prints a table per family, the flag tracker's live set after each op, and every mismatch with a
minimal case and its words. Usually run through run.sh.
"""

import argparse
import collections
import glob
import json
import os
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ORACLE = os.path.dirname(HERE)
sys.dont_write_bytecode = True
sys.path.insert(0, ORACLE)
from oracle import FLAGS, REGS  # noqa: E402
from ref import holds  # noqa: E402

# The assembler's Condition (instruction.rt), in its order: no Overflow/NoOverflow/Sign/NoSign.
ASM_CONDS = ["Below", "AboveOrEqual", "Equal", "NotEqual", "BelowOrEqual", "Above", "Parity", "NoParity",
             "Less", "GreaterOrEqual", "LessOrEqual", "Greater"]
COND_FLAGS = {
    "Below": ["cf"], "AboveOrEqual": ["cf"], "Equal": ["zf"], "NotEqual": ["zf"],
    "BelowOrEqual": ["cf", "zf"], "Above": ["cf", "zf"], "Parity": ["pf"], "NoParity": ["pf"],
    "Less": ["sf", "of"], "GreaterOrEqual": ["sf", "of"], "LessOrEqual": ["zf", "sf", "of"],
    "Greater": ["zf", "sf", "of"],
}
STATES = ["SubLike", "AddLike", "Logic", "Float", "Unknown"]
# What flags.rt promises each state means (its comments): N Z V are SF ZF OF; C is CF (AddLike, and
# Logic, where C = V = 0 as CF = OF = 0) or NOT CF (SubLike, Float). Float has N = V = PF, and SF = OF
# = 0 in x86 (ucomis), which conditions see as N == V.
LIVE = {"SubLike": ["cf", "zf", "sf", "of"], "AddLike": ["cf", "zf", "sf", "of"],
        "Logic": ["cf", "zf", "sf", "of"], "Float": ["cf", "zf", "pf", "sf", "of"], "Unknown": []}
ASM_OPS = {"Alu", "Imul", "Mul", "Div", "Idiv", "Shift", "ShiftImm", "Set", "Cmov", "Mov", "MovAbs", "Cqo",
           "ZeroExtend", "SignExtend", "Rorx", "Bits"}
M64 = (1 << 64) - 1
LLVM_MC = next((p for p in (shutil.which("llvm-mc"), "/opt/homebrew/opt/llvm/bin/llvm-mc") if p and os.path.exists(p)), None)


def decode(state, nzcv):
    n, z, c, v = (nzcv >> 31) & 1, (nzcv >> 30) & 1, (nzcv >> 29) & 1, (nzcv >> 28) & 1
    if state in ("SubLike",):
        return {"cf": 1 - c, "zf": z, "sf": n, "of": v}
    if state in ("AddLike", "Logic"):
        return {"cf": c, "zf": z, "sf": n, "of": v}
    if state == "Float":
        return {"cf": 1 - c, "zf": z, "pf": v, "sf": n ^ v, "of": 0}
    return {}


def no_form(insn):
    """Why the assembler has no instruction for this vector, or None."""
    op = insn["op"]
    if op not in ASM_OPS:
        return "no %s in the assembler" % op
    if "width" in insn and insn["width"] != 64 and op not in ("ZeroExtend", "SignExtend"):
        return "%s has no width %d in the assembler" % (op, insn["width"])
    if op in ("Set", "Cmov") and insn["cond"] not in ASM_CONDS:
        return "no Condition::%s in the assembler" % insn["cond"]
    return None


def outside_contract(insn, regs, out):
    """Why the lowering's documented contract excludes this case, or None."""
    if out.get("fault"):
        return "x86 raises %s; callers rule it out (divide_without_overflow, MIR checks)" % out["fault"]
    if insn["op"] == "Div" and regs["rdx"] != 0:
        return "Div needs rdx = 0 (encode.rt: rdx holds only the extension of rax)"
    if insn["op"] == "Idiv" and regs["rdx"] != (M64 if regs["rax"] >> 63 else 0):
        return "Idiv needs rdx = the sign of rax"
    return None


def reads_flags(insn):
    return insn["op"] in ("Set", "Cmov") or (insn["op"] == "Alu" and insn["alu"] in ("Adc", "Sbb"))


def in_states(insn, flags):
    """The tracker states that can stand for these x86 flags, and the ones the tracker refuses."""
    states = ["SubLike", "AddLike"]
    if flags["cf"] == 0 and flags["of"] == 0:
        states.append("Logic")
    if flags["sf"] == 0 and flags["of"] == 0:
        states.append("Float")
    if not reads_flags(insn):
        states.append("Unknown")
    refused = []
    if insn["op"] in ("Set", "Cmov") and insn["cond"] in ("Parity", "NoParity"):
        refused = [s for s in states if s != "Float"]
        states = [s for s in states if s == "Float"]
    return states, refused


def harness_line(vid, insn, regs, flags, state):
    op = insn["op"]
    t = ["id=%s" % vid, "kind=%s" % op]

    def src(s):
        return "src=reg:%s" % s["reg"] if "reg" in s else "src=imm:%d" % s["imm"]

    if op == "Alu":
        t += ["alu=%s" % insn["alu"], "r=%s" % insn["dst"], src(insn["src"])]
    elif op == "Imul":
        t += ["r=%s" % insn["dst"], src(insn["src"])]
    elif op in ("Mul", "Div", "Idiv"):
        t += ["r=%s" % insn["src"]]
    elif op in ("Shift", "ShiftImm"):
        t += ["shift=%s" % insn["shift"], "r=%s" % insn["dst"]]
        if op == "ShiftImm":
            t.append("n=%x" % insn["imm"])
    elif op == "Set":
        t += ["cond=%s" % insn["cond"], "r=%s" % insn["dst"]]
    elif op == "Cmov":
        t += ["cond=%s" % insn["cond"], "r=%s" % insn["dst"], "from=%s" % insn["src"]]
    elif op == "Mov":
        t += ["r=%s" % insn["dst"], src(insn["src"])]
    elif op == "MovAbs":
        t += ["r=%s" % insn["dst"], "n=%x" % (insn["value"] & M64)]
    elif op == "Cqo":
        pass
    elif op in ("ZeroExtend", "SignExtend"):
        t += ["r=%s" % insn["dst"], "width=%d" % insn.get("width", 64)]
    elif op == "Rorx":
        t += ["r=%s" % insn["dst"], "n=%x" % insn["imm"]]
    elif op == "Bits":
        t += ["bits=%s" % insn["bits"], "r=%s" % insn["dst"], "from=%s" % insn["src"]]
    t.append("regs=" + ",".join("%x" % regs[r] for r in REGS))
    t.append("flags=" + "".join(str(flags[f]) for f in FLAGS))
    t.append("state=%s" % state)
    return " ".join(t)


def parse_result(line):
    d = dict(tok.split("=", 1) for tok in line.split())
    if d.get("regs"):
        d["regs"] = [int(x, 16) for x in d["regs"].split(",")]
    for k in ("nzcv", "tried", "conds"):
        if k in d:
            d[k] = int(d[k], 16)
    d["words"] = [int(w, 16) for w in d.get("words", "").split(",") if w]
    return d


def disassemble(words):
    if not LLVM_MC or not words:
        return [".inst 0x%08x" % w for w in words]
    data = " ".join("0x%02x" % ((w >> (8 * k)) & 0xFF) for w in words for k in range(4))
    p = subprocess.run([LLVM_MC, "--disassemble", "-triple=arm64-apple-macos", "-mattr=+v8.5a"],
                       input=data, capture_output=True, text=True)
    lines = [l.strip() for l in p.stdout.splitlines() if l.strip() and not l.strip().startswith(".")]
    if len(lines) != len(words):
        return [".inst 0x%08x" % w for w in words]
    return ["%-28s // %08x" % (l.replace("\t", " "), w) for l, w in zip(lines, words)]


def compare(vec, res):
    """The mismatches of one harness result with its vector, and what was compared."""
    insn, regs, flags, out = vec["insn"], vec["regs"], vec["in"]["flags"], vec["out"]
    stats = collections.Counter()
    bad = []
    if res["status"] != "ok":
        return [("status", "%s (signal %s)" % (res["status"], res.get("sig")))], stats
    want_regs = dict(regs)
    for r, v in out["regs"].items():
        want_regs[r] = int(v, 16)
    for k, r in enumerate(REGS):
        if r in out.get("undefined", []):
            continue
        stats["regs"] += 1
        if res["regs"][k] != want_regs[r]:
            bad.append(("reg " + r, "got 0x%016x, want 0x%016x" % (res["regs"][k], want_regs[r])))
    if res["sentinels"] != "-":
        bad.append(("sentinel", "unmapped A64 registers changed: %s" % res["sentinels"]))
    after = res["after"]
    got = decode(after, res["nzcv"])
    out_flags = out["flags"]
    for f in LIVE[after]:
        if f in out_flags:
            stats["flags"] += 1
            if got[f] != out_flags[f]:
                bad.append(("flag " + f, "state %s: got %d, want %d (nzcv %x)" % (after, got[f], out_flags[f], res["nzcv"])))
        else:
            stats["live_but_undefined"] += 1
    for k, c in enumerate(ASM_CONDS):
        if not res["tried"] >> k & 1:
            continue
        if not all(f in out_flags for f in COND_FLAGS[c]):
            stats["cond_needs_undefined"] += 1
            continue
        stats["conds"] += 1
        want = int(bool(holds(out_flags, c)))
        g = res["conds"] >> k & 1
        if g != want:
            bad.append(("cond " + c, "state %s: read %d, want %d" % (after, g, want)))
    stats["dropped"] += sum(1 for f in ("cf", "zf", "sf", "of", "pf") if f in out_flags and f not in LIVE[after])
    return bad, stats


def operands(insn):
    op = insn["op"]
    rs = []
    for k in ("dst", "src"):
        v = insn.get(k)
        if isinstance(v, str):
            rs.append(v)
        elif isinstance(v, dict) and "reg" in v:
            rs.append(v["reg"])
    if op in ("Mul", "Div", "Idiv", "Cqo"):
        rs += ["rax", "rdx"]
    if op == "Shift":
        rs.append("rcx")
    return list(dict.fromkeys(rs))


def weight(vec):
    return sum(bin(vec["regs"][r]).count("1") for r in operands(vec["insn"]))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("files", nargs="*", help="vector files (default: ../vectors/*.jsonl)")
    ap.add_argument("--harness", required=True)
    ap.add_argument("--json", help="write every mismatch and the per-family counts here")
    ap.add_argument("--quiet", action="store_true", help="only the totals line")
    args = ap.parse_args()
    files = args.files or sorted(glob.glob(os.path.join(ORACLE, "vectors", "*.jsonl")))

    vectors, lines, keys = [], [], []
    fam_rows = collections.OrderedDict()
    for path in files:
        fam = os.path.basename(path)[:-len(".jsonl")]
        row = fam_rows.setdefault(fam, collections.Counter())
        for text in open(path):
            if not text.strip():
                continue
            v = json.loads(text)
            v["family"] = fam
            v["regs"] = {r: int(x, 16) for r, x in v["in"]["regs"].items()}
            row["vectors"] += 1
            why = no_form(v["insn"])
            if why:
                row["no_form"] += 1
                row.setdefault("no_form_why", collections.Counter())
                row["no_form_why"][why] += 1
                continue
            excluded = outside_contract(v["insn"], v["regs"], v["out"])
            if excluded:
                row["outside"] += 1
                row.setdefault("outside_why", collections.Counter())
                row["outside_why"][excluded] += 1
                continue
            states, refused = in_states(v["insn"], v["in"]["flags"])
            row["refused"] += len(refused)
            for s in states:
                keys.append((len(vectors), s))
                lines.append(harness_line(v["id"], v["insn"], v["regs"], v["in"]["flags"], s))
            vectors.append(v)

    p = subprocess.run([args.harness], input="\n".join(lines) + "\n", capture_output=True, text=True)
    if p.returncode != 0:
        print("harness failed (%d):\n%s" % (p.returncode, p.stderr[-4000:]), file=sys.stderr)
        sys.exit(2)
    results = [parse_result(l) for l in p.stdout.splitlines() if l.strip()]
    if len(results) != len(lines):
        print("harness gave %d results for %d cases\n%s" % (len(results), len(lines), p.stderr[-4000:]), file=sys.stderr)
        sys.exit(2)

    mismatches = []
    tracker = collections.defaultdict(set)  # op -> after states (from a defined input state)
    for (vi, state), res in zip(keys, results):
        v = vectors[vi]
        assert res["id"] == v["id"] and res["state"] == state
        row = fam_rows[v["family"]]
        bad, stats = compare(v, res)
        row["runs"] += 1
        row.update(stats)
        op = v["insn"]["op"] + ("(%s)" % v["insn"]["alu"] if v["insn"]["op"] == "Alu" else "")
        if res["status"] == "ok":
            tracker[op].add((state, res["after"]))
            row["words"] = max(row["words"], len(res["words"]))
        if bad:
            row["mismatch"] += 1
            mismatches.append((v, state, res, bad))
        else:
            row["pass"] += 1

    if not args.quiet:
        hdr = ("family", "vectors", "no-form", "outside", "runs", "pass", "MISMATCH", "regs", "flags", "conds",
               "dropped", "max words")
        print("%-10s %7s %7s %7s %6s %6s %8s %6s %6s %6s %7s %9s" % hdr)
        for fam, row in fam_rows.items():
            print("%-10s %7d %7d %7d %6d %6d %8d %6d %6d %6d %7d %9d" % (
                fam, row["vectors"], row["no_form"], row["outside"], row["runs"], row["pass"], row["mismatch"],
                row["regs"], row["flags"], row["conds"], row["dropped"], row["words"]))
        print()
        print("runs = vector x input flags state (SubLike, AddLike, Logic if CF=OF=0, Float if SF=OF=0, and")
        print("Unknown for ops that read no flags). regs/flags/conds = values compared. dropped = flags that")
        print("x86 defines but the tracker state after the words does not keep (by design: those ops leave")
        print("the state Unknown or keep fewer flags).")
        print()
        print("Skipped, by reason:")
        for fam, row in fam_rows.items():
            for k in ("no_form_why", "outside_why"):
                for why, n in row.get(k, {}).items():
                    print("  %-8s %4d  %s" % (fam, n, why))
            if row["refused"]:
                print("  %-8s %4d  input states the tracker refuses for Parity/NoParity (integer state)" % (fam, row["refused"]))
        print()
        print("Flag tracker: input state -> state after the words, and the x86 flags it keeps live")
        for op in sorted(tracker):
            pairs = sorted(tracker[op], key=lambda p: STATES.index(p[0]))
            text = ", ".join("%s->%s" % p for p in pairs)
            afters = sorted({a for _, a in pairs}, key=STATES.index)
            live = "; ".join("%s: %s" % (a, " ".join(LIVE[a]) or "none") for a in afters)
            print("  %-14s %s   [%s]" % (op, text, live))
        print()

    # One minimal case per kind of mismatch: the same op and the same failing field.
    groups = collections.OrderedDict()
    for v, state, res, bad in mismatches:
        for what, detail in bad:
            key = (v["family"], v["insn"]["op"], v["insn"].get("alu"), v["insn"].get("cond") or v["insn"].get("shift")
                   or v["insn"].get("bits"), what.split()[0] + ("" if what.startswith("reg") else " " + what.split()[-1]), state)
            groups.setdefault(key, []).append((v, state, res, what, detail))
    if mismatches:
        print("MISMATCHES: %d runs, %d kinds" % (len(mismatches), len(groups)))
        for key, items in groups.items():
            v, state, res, what, detail = min(items, key=lambda it: weight(it[0]))
            print("- %s %s, input state %s: %s %s  (%d runs like this)" % (v["id"], v["asm"], state, what, detail, len(items)))
            print("    insn %s" % json.dumps(v["insn"]))
            print("    in: %s  flags %s" % (", ".join("%s=0x%x" % (r, v["regs"][r]) for r in operands(v["insn"])),
                                         "".join("%s=%d " % (f, v["in"]["flags"][f]) for f in FLAGS).strip()))
            print("    x86 out: %s" % json.dumps(v["out"]))
            for w in disassemble(res.get("words", [])):
                print("      " + w)
    total = sum(r["runs"] for r in fam_rows.values())
    print("%d vectors, %d runs, %d pass, %d mismatch, %d without an assembler form, %d outside the contract" % (
        sum(r["vectors"] for r in fam_rows.values()), total, sum(r["pass"] for r in fam_rows.values()),
        len(mismatches), sum(r["no_form"] for r in fam_rows.values()), sum(r["outside"] for r in fam_rows.values())))
    if args.json:
        with open(args.json, "w") as f:
            json.dump({"families": {k: {kk: (dict(vv) if isinstance(vv, collections.Counter) else vv)
                                        for kk, vv in r.items()} for k, r in fam_rows.items()},
                       "mismatches": [{"id": v["id"], "asm": v["asm"], "state": s, "bad": bad, "words": res.get("words")}
                                      for v, s, res, bad in mismatches]}, f, indent=1)
    sys.exit(1 if mismatches else 0)


if __name__ == "__main__":
    main()
