#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Makes the vector files in vectors/ from the x86 model (oracle.py), and checks them.

    gen_vectors.py facts             # the hand-computed facts only
    gen_vectors.py all [--seed N]    # facts, then every family into vectors/<family>.jsonl
    gen_vectors.py all --only mov,bits   # facts, then only those families

Every answer of the model is also compared with ref.py, a reference written from the SDM; a
disagreement stops the run unless --keep-going is given, and is then written into the vector as
"ref_disagrees". The facts are checked against values worked out by hand.
"""

import argparse
import json
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import oracle  # noqa: E402
from oracle import CONDITIONS, FLAGS, REGS  # noqa: E402
from ref import ref  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
VECTORS = os.path.join(HERE, "vectors")
M64 = (1 << 64) - 1

EDGES = [
    0, 1, 2, 3, 0x7F, 0x80, 0xFF, 0x100, 0x7FFF, 0x8000, 0xFFFF, 0x10000, 0x7FFFFFFF, 0x80000000,
    0xFFFFFFFF, 0x100000000, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF,
    0xFFFFFFFFFFFFFFFE, 0x8000000000000001, 0xFFFFFFFF80000000, 0xFFFFFFFF7FFFFFFF, 0xF, 0x10,
    0x5555555555555555, 0xAAAAAAAAAAAAAAAA,
]
EDGE_IMMS = [
    0, 1, -1, 2, -2, 4095, -4095, 4096, -4096, 4097, 0xFFF000, -0xFFF000, 0xFFFFFF, -0xFFFFFF,
    0x1000000, 0x7FFFFFFF, -0x80000000, -0x7FFFFFFF, 0xFF, 0xFFFF, -256, 255, 0x55555555,
    0x0F0F0F0F, -16, 0x7FFFF000, 15, 16,
]
# Operands are drawn from these: rsp is left out, as the code generators keep it for the stack.
OPERANDS = [r for r in REGS if r != "rsp"]


class Gen:
    def __init__(self, seed):
        self.rng = random.Random(seed)

    def value(self):
        k = self.rng.randrange(5)
        if k == 0:
            return self.rng.choice(EDGES)
        if k == 1:
            return self.rng.getrandbits(64)
        if k == 2:
            return (self.rng.randrange(1000) - 500) & M64
        if k == 3:
            return self.rng.getrandbits(64) >> self.rng.randrange(64)
        # Near a power of two, either sign.
        v = (1 << self.rng.randrange(64)) + self.rng.randrange(-2, 3)
        return (-v if self.rng.randrange(2) else v) & M64

    def imm(self):
        if self.rng.randrange(2):
            return self.rng.choice(EDGE_IMMS)
        return self.rng.randrange(-(1 << 31), 1 << 31)

    def reg(self):
        return self.rng.choice(OPERANDS)

    def state(self):
        regs = {r: self.value() for r in REGS}
        flags = {f: self.rng.randrange(2) for f in FLAGS}
        return regs, flags


def asm(insn):
    op = insn["op"]

    def src(s):
        return s["reg"] if "reg" in s else str(s["imm"])

    if op == "Alu":
        return "%s %s, %s" % (insn["alu"].lower(), insn["dst"], src(insn["src"]))
    if op == "Test":
        return "test %s, %s" % (insn["dst"], src(insn["src"]))
    if op == "Neg":
        return "neg %s" % insn["dst"]
    if op == "Imul":
        s = insn["src"]
        if "imm" in s:
            return "imul %s, %s, %d" % (insn["dst"], insn["dst"], s["imm"])
        return "imul %s, %s" % (insn["dst"], s["reg"])
    if op in ("Mul", "Div", "Idiv"):
        return "%s %s" % (op.lower(), insn["src"])
    if op == "Shift":
        return "%s %s, cl" % (insn["shift"].lower(), insn["dst"])
    if op == "ShiftImm":
        return "%s %s, %d" % (insn["shift"].lower(), insn["dst"], insn["imm"])
    if op == "Set":
        return "set%s %s (low byte)" % (insn["cond"], insn["dst"])
    if op == "Cmov":
        return "cmov%s %s, %s" % (insn["cond"], insn["dst"], insn["src"])
    if op == "Mov":
        return "mov %s, %s" % (insn["dst"], src(insn["src"]))
    if op == "MovAbs":
        return "movabs %s, 0x%x" % (insn["dst"], insn["value"])
    if op == "Cqo":
        return "cqo"
    if op in ("ZeroExtend", "SignExtend"):
        return "%s %s, %d bits" % ("zero-extend" if op == "ZeroExtend" else "sign-extend", insn["dst"], insn["width"])
    if op == "Rorx":
        return "rorx %s, %s, %d" % (insn["dst"], insn["dst"], insn["imm"])
    if op == "Bits":
        return "%s %s, %s" % (insn["bits"].lower(), insn["dst"], insn["src"])
    return json.dumps(insn)


def regs_hex(regs):
    return {r: "0x%016x" % regs[r] for r in REGS}


def vector(name, insn, regs, flags, got):
    """One line of a vector file: the input state, and the result as changes to it."""
    line = {"id": name, "asm": asm(insn), "insn": insn,
            "in": {"regs": regs_hex(regs), "flags": dict(flags)}}
    if got["fault"]:
        line["out"] = {"fault": got["fault"]}
    else:
        changed = {r: v for r, v in got["regs"].items() if int(v, 16) != regs[r]}
        line["out"] = {"fault": None, "regs": changed, "flags": got["flags"], "undefined": got["undefined"]}
        if "vendor_dependent" in got:
            line["out"]["vendor_dependent"] = got["vendor_dependent"]
    return line


def compare(got, want):
    """The differences between the model's merged answer and the reference's."""
    diffs = []
    if got.get("fault") != want.get("fault"):
        return ["fault: model %r, ref %r" % (got.get("fault"), want.get("fault"))]
    if got["fault"]:
        return []
    for r in REGS:
        g = got["regs"].get(r)
        w = "0x%016x" % want["regs"][r]
        if g != w:
            diffs.append("%s: model %s, ref %s" % (r, g, w))
    if sorted(got["undefined"]) != sorted(want["undefined"]):
        diffs.append("undefined: model %s, ref %s" % (got["undefined"], want["undefined"]))
    for f in FLAGS:
        if f in got["flags"] and f in want["flags"] and got["flags"][f] != want["flags"][f]:
            diffs.append("%s: model %d, ref %d" % (f, got["flags"][f], want["flags"][f]))
    return diffs


# ---- Facts worked out by hand. Each gives the input that matters (other registers and flags are
# zero) and what must come out; "flags" lists only the flags checked, "undefined" (if present) must
# be exactly the flags the model leaves open.

def fact(insn, given_regs, given_flags, why, **expect):
    return (insn, given_regs, given_flags, why, expect)


def alu(name, dst, src, width=64):
    insn = {"op": "Alu", "alu": name, "dst": dst, "src": src}
    if width != 64:
        insn["width"] = width
    return insn


FACTS = [
    fact(alu("Add", "rax", {"reg": "rcx"}, 32), {"rax": 0x7FFFFFFF, "rcx": 1}, {},
         "32-bit 0x7fffffff+1 overflows: OF and SF, no CF, and the upper half is cleared",
         regs={"rax": 0x80000000}, flags={"of": 1, "sf": 1, "cf": 0, "zf": 0, "pf": 1, "af": 1}),
    fact(alu("Add", "rax", {"reg": "rcx"}), {"rax": 0x7FFFFFFF, "rcx": 1}, {},
         "the same in 64 bits does not overflow",
         regs={"rax": 0x80000000}, flags={"of": 0, "sf": 0, "cf": 0, "zf": 0}),
    fact(alu("Add", "rax", {"reg": "rcx"}), {"rax": 0x7FFFFFFFFFFFFFFF, "rcx": 1}, {},
         "64-bit INT64_MAX+1 sets OF and SF",
         regs={"rax": 0x8000000000000000}, flags={"of": 1, "sf": 1, "cf": 0, "zf": 0, "af": 1, "pf": 1}),
    fact(alu("Sub", "rax", {"reg": "rcx"}), {"rax": 0, "rcx": 1}, {},
         "0-1 borrows: CF, SF, AF; 0xff has eight ones so PF",
         regs={"rax": M64}, flags={"cf": 1, "sf": 1, "of": 0, "zf": 0, "af": 1, "pf": 1}, undefined=[]),
    fact(alu("Sub", "rax", {"imm": 1}), {"rax": 0}, {}, "sub 0,1 with an immediate",
         regs={"rax": M64}, flags={"cf": 1, "sf": 1, "of": 0, "zf": 0}),
    fact(alu("Add", "rax", {"imm": 1}), {"rax": M64}, {}, "-1+1 wraps to 0: CF, ZF, AF, PF",
         regs={"rax": 0}, flags={"cf": 1, "zf": 1, "of": 0, "sf": 0, "af": 1, "pf": 1}),
    fact(alu("Add", "rax", {"imm": -1}), {"rax": 0}, {}, "the immediate -1 is sign-extended to 64 bits",
         regs={"rax": M64}, flags={"cf": 0, "zf": 0, "sf": 1, "of": 0}),
    fact(alu("Sub", "rax", {"reg": "rcx"}), {"rax": 0x8000000000000000, "rcx": 1}, {},
         "INT64_MIN-1 overflows to INT64_MAX",
         regs={"rax": 0x7FFFFFFFFFFFFFFF}, flags={"of": 1, "sf": 0, "cf": 0, "zf": 0}),
    fact(alu("Cmp", "rax", {"imm": 5}), {"rax": 5}, {"cf": 1}, "cmp of equals: ZF, no CF, rax kept",
         regs={"rax": 5}, flags={"zf": 1, "cf": 0, "sf": 0, "of": 0}),
    fact(alu("Cmp", "rax", {"reg": "rcx"}), {"rax": 1, "rcx": 2}, {}, "1 below 2 unsigned and less signed",
         regs={"rax": 1}, flags={"cf": 1, "sf": 1, "of": 0, "zf": 0}),
    fact(alu("Cmp", "rax", {"reg": "rcx"}), {"rax": M64, "rcx": 1}, {},
         "-1 vs 1: above unsigned (no CF), less signed (SF != OF)",
         flags={"cf": 0, "sf": 1, "of": 0, "zf": 0}),
    fact(alu("Xor", "rax", {"reg": "rax"}), {"rax": 0x1234}, {"cf": 1, "of": 1},
         "xor rax,rax: zero, ZF and PF, clears CF and OF; AF is undefined",
         regs={"rax": 0}, flags={"zf": 1, "pf": 1, "cf": 0, "of": 0, "sf": 0}, undefined=["af"]),
    fact(alu("And", "rax", {"imm": -1}), {"rax": 0x8000000000000000}, {"cf": 1},
         "and with -1 keeps the value, SF from bit 63", regs={"rax": 0x8000000000000000},
         flags={"sf": 1, "zf": 0, "cf": 0, "of": 0, "pf": 1}),
    fact(alu("Or", "rax", {"imm": 0x80}), {"rax": 0}, {}, "or sets one bit: PF odd -> 0",
         regs={"rax": 0x80}, flags={"pf": 0, "zf": 0, "sf": 0}),
    fact(alu("Adc", "rax", {"reg": "rcx"}), {"rax": M64, "rcx": 0}, {"cf": 1},
         "adc -1+0+CF wraps: CF and ZF", regs={"rax": 0}, flags={"cf": 1, "zf": 1, "of": 0}),
    fact(alu("Adc", "rax", {"reg": "rcx"}), {"rax": 0x7FFFFFFFFFFFFFFF, "rcx": 0}, {"cf": 1},
         "adc INT64_MAX+0+1 overflows", regs={"rax": 0x8000000000000000}, flags={"of": 1, "cf": 0, "sf": 1}),
    fact(alu("Sbb", "rax", {"reg": "rcx"}), {"rax": 0, "rcx": 0}, {"cf": 1},
         "sbb 0-0-CF borrows", regs={"rax": M64}, flags={"cf": 1, "sf": 1, "zf": 0, "of": 0}),
    fact(alu("Sbb", "rax", {"reg": "rcx"}), {"rax": 5, "rcx": 5}, {"cf": 0},
         "sbb without carry is sub", regs={"rax": 0}, flags={"cf": 0, "zf": 1}),
    fact({"op": "Test", "dst": "rax", "src": {"reg": "rcx"}}, {"rax": 0xF0, "rcx": 0x0F}, {"cf": 1, "of": 1},
         "test of disjoint bits: ZF, CF and OF cleared, rax kept", regs={"rax": 0xF0},
         flags={"zf": 1, "cf": 0, "of": 0, "sf": 0, "pf": 1}),
    fact({"op": "Neg", "dst": "rax"}, {"rax": 0}, {"cf": 1}, "neg 0: CF clear, ZF",
         regs={"rax": 0}, flags={"cf": 0, "zf": 1, "of": 0}),
    fact({"op": "Neg", "dst": "rax"}, {"rax": 1}, {}, "neg 1: -1 and CF",
         regs={"rax": M64}, flags={"cf": 1, "sf": 1, "of": 0, "zf": 0}),
    fact({"op": "Neg", "dst": "rax"}, {"rax": 0x8000000000000000}, {}, "neg INT64_MIN overflows to itself",
         regs={"rax": 0x8000000000000000}, flags={"cf": 1, "of": 1, "sf": 1}),
    fact({"op": "Imul", "dst": "rax", "src": {"reg": "rcx"}}, {"rax": 0x4000000000000000, "rcx": 2}, {},
         "2^62*2 does not fit signed: CF=OF=1", regs={"rax": 0x8000000000000000}, flags={"cf": 1, "of": 1},
         undefined=["pf", "af", "zf", "sf"]),
    fact({"op": "Imul", "dst": "rax", "src": {"reg": "rcx"}}, {"rax": M64, "rcx": M64}, {"cf": 1, "of": 1},
         "-1*-1 = 1 fits: CF=OF=0", regs={"rax": 1}, flags={"cf": 0, "of": 0}),
    fact({"op": "Imul", "dst": "rax", "src": {"imm": -1}}, {"rax": 0x8000000000000000}, {},
         "imul r,r,-1 of INT64_MIN overflows", regs={"rax": 0x8000000000000000}, flags={"cf": 1, "of": 1}),
    fact({"op": "Mul", "src": "rcx"}, {"rax": M64, "rcx": M64}, {},
         "(2^64-1)^2 = 2^128 - 2^65 + 1: rdx 0xff..fe, rax 1, CF=OF=1",
         regs={"rax": 1, "rdx": 0xFFFFFFFFFFFFFFFE}, flags={"cf": 1, "of": 1}, undefined=["pf", "af", "zf", "sf"]),
    fact({"op": "Mul", "src": "rcx"}, {"rax": 3, "rcx": 5, "rdx": 99}, {}, "small product clears rdx, CF=OF=0",
         regs={"rax": 15, "rdx": 0}, flags={"cf": 0, "of": 0}),
    fact({"op": "Mul", "src": "rdx"}, {"rax": 1 << 32, "rdx": 1 << 32}, {}, "mul rdx: 2^64 -> rdx 1, rax 0",
         regs={"rax": 0, "rdx": 1}, flags={"cf": 1, "of": 1}),
    fact({"op": "Div", "src": "rcx"}, {"rax": 7, "rcx": 0}, {}, "divide by zero is #DE", fault="#DE"),
    fact({"op": "Div", "src": "rcx"}, {"rax": 0, "rdx": 1, "rcx": 1}, {}, "quotient 2^64 does not fit: #DE",
         fault="#DE"),
    fact({"op": "Div", "src": "rcx"}, {"rax": 100, "rdx": 0, "rcx": 7}, {}, "100/7 = 14 rem 2",
         regs={"rax": 14, "rdx": 2}, undefined=list(FLAGS)),
    fact({"op": "Div", "src": "rcx"}, {"rax": 0, "rdx": 1, "rcx": 2}, {}, "2^64/2 = 2^63",
         regs={"rax": 0x8000000000000000, "rdx": 0}),
    fact({"op": "Idiv", "src": "rcx"}, {"rax": 0x8000000000000000, "rdx": M64, "rcx": M64}, {},
         "INT64_MIN / -1 does not fit: #DE", fault="#DE"),
    fact({"op": "Idiv", "src": "rcx"}, {"rax": (-7) & M64, "rdx": M64, "rcx": 2}, {},
         "-7/2 truncates: -3 rem -1", regs={"rax": (-3) & M64, "rdx": M64}),
    fact({"op": "Idiv", "src": "rcx"}, {"rax": 7, "rdx": 0, "rcx": (-2) & M64}, {},
         "7/-2 = -3 rem 1", regs={"rax": (-3) & M64, "rdx": 1}),
    fact({"op": "Idiv", "src": "rcx"}, {"rax": 7, "rdx": 0, "rcx": 0}, {}, "idiv by zero is #DE", fault="#DE"),
    fact({"op": "ShiftImm", "shift": "Shl", "dst": "rax", "imm": 63}, {"rax": 1}, {},
         "1<<63, CF is bit 1 = 0", regs={"rax": 0x8000000000000000}, flags={"cf": 0, "sf": 1, "zf": 0},
         undefined=["af", "of"]),
    fact({"op": "ShiftImm", "shift": "Shl", "dst": "rax", "imm": 1}, {"rax": 0x8000000000000000}, {},
         "shl 1 of bit 63: zero, CF, OF = CF xor SF = 1", regs={"rax": 0},
         flags={"cf": 1, "zf": 1, "of": 1, "sf": 0}, undefined=["af"]),
    fact({"op": "ShiftImm", "shift": "Shl", "dst": "rax", "imm": 64}, {"rax": 5}, {"cf": 1, "zf": 1, "af": 1},
         "the count is taken mod 64: 64 is 0, nothing changes, flags kept", regs={"rax": 5},
         flags={"cf": 1, "zf": 1, "af": 1, "of": 0, "sf": 0, "pf": 0}, undefined=[]),
    fact({"op": "Shift", "shift": "Shl", "dst": "rax"}, {"rax": 5, "rcx": 0x41}, {},
         "shl by cl=65 shifts by 1", regs={"rax": 10}, flags={"cf": 0, "of": 0}),
    fact({"op": "ShiftImm", "shift": "Shr", "dst": "rax", "imm": 1}, {"rax": 0x8000000000000001}, {},
         "shr 1: CF from bit 0, OF = old bit 63", regs={"rax": 0x4000000000000000},
         flags={"cf": 1, "of": 1, "sf": 0}),
    fact({"op": "ShiftImm", "shift": "Sar", "dst": "rax", "imm": 63}, {"rax": 0x8000000000000000}, {},
         "sar 63 of INT64_MIN: -1, CF = bit 62 = 0", regs={"rax": M64}, flags={"cf": 0, "sf": 1}),
    fact({"op": "ShiftImm", "shift": "Sar", "dst": "rax", "imm": 1}, {"rax": M64}, {"of": 1},
         "sar 1 of -1: -1, CF, OF=0", regs={"rax": M64}, flags={"cf": 1, "of": 0}),
    fact({"op": "Shift", "shift": "Shr", "dst": "rcx"}, {"rcx": 0x104}, {},
         "shr rcx, cl: shifts rcx by its own low six bits (4)", regs={"rcx": 0x10}, flags={"cf": 0}),
    fact({"op": "Set", "cond": "Below", "dst": "rax"}, {"rax": 0x1234567890ABCDEF}, {"cf": 1},
         "setb: low byte 1, other bytes kept", regs={"rax": 0x1234567890ABCD01}),
    fact({"op": "Set", "cond": "AboveOrEqual", "dst": "rsi"}, {"rsi": 0xFF}, {"cf": 1},
         "setae of sil when CF: 0", regs={"rsi": 0}),
    fact({"op": "Set", "cond": "Less", "dst": "rax"}, {"rax": 0}, {"sf": 1, "of": 0}, "setl: SF != OF",
         regs={"rax": 1}),
    fact({"op": "Set", "cond": "Greater", "dst": "rax"}, {"rax": 0}, {"zf": 0, "sf": 1, "of": 1},
         "setg: !ZF and SF == OF", regs={"rax": 1}),
    fact({"op": "Set", "cond": "BelowOrEqual", "dst": "rax"}, {"rax": 0}, {"zf": 1}, "setbe on ZF",
         regs={"rax": 1}),
    fact({"op": "Set", "cond": "Parity", "dst": "rax"}, {"rax": 0}, {"pf": 1}, "setp on PF", regs={"rax": 1}),
    fact({"op": "Set", "cond": "Overflow", "dst": "rax"}, {"rax": 0xFF}, {"of": 0}, "seto, no OF: 0",
         regs={"rax": 0}),
    fact({"op": "Cmov", "cond": "Equal", "dst": "rax", "src": "rcx"}, {"rax": 1, "rcx": 2}, {"zf": 1},
         "cmove taken", regs={"rax": 2}),
    fact({"op": "Cmov", "cond": "Equal", "dst": "rax", "src": "rcx"}, {"rax": 1, "rcx": 2}, {"zf": 0},
         "cmove not taken", regs={"rax": 1}),
    fact({"op": "Cmov", "cond": "Equal", "dst": "rax", "src": "rcx", "width": 32},
         {"rax": 0xFFFFFFFF00000001, "rcx": 2}, {"zf": 0},
         "32-bit cmov not taken still clears the upper half", regs={"rax": 1}),
    # Moves, extensions, rorx and the bit counts (added in wave 3).
    fact({"op": "Mov", "dst": "rax", "src": {"imm": -1}}, {"rax": 5}, {"cf": 1, "zf": 1},
         "mov r, imm32 sign-extends; flags kept", regs={"rax": M64}, flags={"cf": 1, "zf": 1, "sf": 0, "of": 0},
         undefined=[]),
    fact({"op": "Mov", "dst": "rax", "src": {"imm": 0x7FFFFFFF}}, {"rax": M64}, {},
         "mov r, 0x7fffffff: the upper half is zero", regs={"rax": 0x7FFFFFFF}),
    fact({"op": "Mov", "dst": "rbx", "src": {"reg": "rcx"}}, {"rbx": 1, "rcx": 0x8000000000000001}, {"of": 1},
         "mov r, r copies 64 bits; flags kept", regs={"rbx": 0x8000000000000001, "rcx": 0x8000000000000001},
         flags={"of": 1}),
    fact({"op": "MovAbs", "dst": "r9", "value": 0x123456789ABCDEF0}, {}, {"sf": 1},
         "movabs: all 64 bits", regs={"r9": 0x123456789ABCDEF0}, flags={"sf": 1}),
    fact({"op": "Cqo"}, {"rax": 0x8000000000000000, "rdx": 7}, {}, "cqo of a negative rax: rdx = -1",
         regs={"rax": 0x8000000000000000, "rdx": M64}),
    fact({"op": "Cqo"}, {"rax": 0x7FFFFFFFFFFFFFFF, "rdx": 7}, {"cf": 1}, "cqo of a positive rax: rdx = 0, flags kept",
         regs={"rdx": 0}, flags={"cf": 1}),
    fact({"op": "ZeroExtend", "dst": "rsi", "width": 8}, {"rsi": 0xFFFFFFFFFFFFFF80}, {},
         "movzx esi, sil: low byte, upper bits cleared", regs={"rsi": 0x80}),
    fact({"op": "ZeroExtend", "dst": "rax", "width": 16}, {"rax": 0x123456789ABCDEF0}, {}, "movzx eax, ax",
         regs={"rax": 0xDEF0}),
    fact({"op": "ZeroExtend", "dst": "rax", "width": 32}, {"rax": 0xFFFFFFFF80000000}, {}, "mov eax, eax clears the upper half",
         regs={"rax": 0x80000000}),
    fact({"op": "ZeroExtend", "dst": "rax", "width": 64}, {"rax": 0xFFFFFFFF80000000}, {}, "64 bits: mov rax, rax",
         regs={"rax": 0xFFFFFFFF80000000}),
    fact({"op": "SignExtend", "dst": "rdi", "width": 8}, {"rdi": 0x1234567890ABCD80}, {}, "movsx rdi, dil of 0x80: -128",
         regs={"rdi": 0xFFFFFFFFFFFFFF80}),
    fact({"op": "SignExtend", "dst": "rax", "width": 16}, {"rax": 0x7FFF}, {}, "movsx rax, ax of 0x7fff: positive",
         regs={"rax": 0x7FFF}),
    fact({"op": "SignExtend", "dst": "rax", "width": 32}, {"rax": 0x80000000}, {}, "movsxd rax, eax of 0x80000000",
         regs={"rax": 0xFFFFFFFF80000000}),
    fact({"op": "Rorx", "dst": "rax", "imm": 1}, {"rax": 1}, {"cf": 0, "zf": 1}, "rorx by 1 of 1: bit 63; flags kept",
         regs={"rax": 0x8000000000000000}, flags={"cf": 0, "zf": 1}, undefined=[]),
    fact({"op": "Rorx", "dst": "rax", "imm": 68}, {"rax": 0x10}, {}, "rorx count mod 64: 68 is 4",
         regs={"rax": 1}),
    fact({"op": "Bits", "bits": "Popcnt", "dst": "rax", "src": "rcx"}, {"rax": 9, "rcx": 0}, {"cf": 1, "of": 1, "sf": 1},
         "popcnt 0: 0, ZF, every other flag cleared", regs={"rax": 0},
         flags={"zf": 1, "cf": 0, "of": 0, "sf": 0, "pf": 0, "af": 0}, undefined=[]),
    fact({"op": "Bits", "bits": "Popcnt", "dst": "rax", "src": "rax"}, {"rax": M64}, {}, "popcnt rax, rax of -1: 64",
         regs={"rax": 64}, flags={"zf": 0}),
    fact({"op": "Bits", "bits": "Lzcnt", "dst": "rax", "src": "rcx"}, {"rcx": 0}, {}, "lzcnt 0: 64 and CF",
         regs={"rax": 64}, flags={"cf": 1, "zf": 0}, undefined=["pf", "af", "sf", "of"]),
    fact({"op": "Bits", "bits": "Lzcnt", "dst": "rax", "src": "rcx"}, {"rcx": 0x8000000000000000}, {},
         "lzcnt of bit 63: 0 and ZF", regs={"rax": 0}, flags={"cf": 0, "zf": 1}),
    fact({"op": "Bits", "bits": "Tzcnt", "dst": "rax", "src": "rcx"}, {"rcx": 0}, {}, "tzcnt 0: 64 and CF",
         regs={"rax": 64}, flags={"cf": 1, "zf": 0}, undefined=["pf", "af", "sf", "of"]),
    fact({"op": "Bits", "bits": "Tzcnt", "dst": "rcx", "src": "rcx"}, {"rcx": 0x28}, {}, "tzcnt rcx, rcx of 0x28: 3",
         regs={"rcx": 3}, flags={"cf": 0, "zf": 0}),
]


def full_state(regs, flags):
    r = {k: 0 for k in REGS}
    r.update(regs)
    f = {k: 0 for k in FLAGS}
    f.update(flags)
    return r, f


def check_facts(work):
    cases = [(insn,) + full_state(regs, flags) for insn, regs, flags, _, _ in FACTS]
    results, seconds = oracle.evaluate(cases, work=work)
    failures, lines = 0, []
    for (insn, regs, flags, why, expect), (_, r, f), got in zip(FACTS, cases, results):
        problems = []
        if "fault" in expect:
            if got["fault"] != expect["fault"]:
                problems.append("fault %r, expected %r" % (got["fault"], expect["fault"]))
        else:
            if got["fault"]:
                problems.append("faulted: %r" % got["fault"])
            else:
                for k, v in expect.get("regs", {}).items():
                    if got["regs"].get(k) != "0x%016x" % v:
                        problems.append("%s = %s, expected 0x%016x" % (k, got["regs"].get(k), v))
                for k, v in expect.get("flags", {}).items():
                    if got["flags"].get(k) != v:
                        problems.append("%s = %s, expected %d" % (k, got["flags"].get(k), v))
                if "undefined" in expect and sorted(got["undefined"]) != sorted(expect["undefined"]):
                    problems.append("undefined %s, expected %s" % (got["undefined"], expect["undefined"]))
        diffs = compare(got, ref(insn, r, f))
        problems += ["ref: " + d for d in diffs]
        failures += bool(problems)
        print("%-4s %-44s %s" % ("ok" if not problems else "FAIL", asm(insn), why))
        for p in problems:
            print("       " + p)
        lines.append(dict(vector("fact-%02d" % len(lines), insn, r, f, got), why=why))
    print("%d facts, %d failed, %.2f s in antt" % (len(FACTS), failures, seconds))
    return failures, lines


# ---- The families.

def family_cases(g):
    fams = {}

    def add(fam, insn, state=None):
        regs, flags = state or g.state()
        fams.setdefault(fam, []).append((insn, regs, flags))

    for name in ("Add", "Sub", "Adc", "Sbb", "And", "Or", "Xor", "Cmp"):
        fam = name.lower()
        for _ in range(110):
            add(fam, alu(name, g.reg(), {"reg": g.reg()}))
        for _ in range(60):
            add(fam, alu(name, g.reg(), {"imm": g.imm()}))
        for _ in range(10):  # the same register on both sides
            r = g.reg()
            add(fam, alu(name, r, {"reg": r}))
        for a in (0, 1, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, M64):  # a few exact corners
            for b in (0, 1, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, M64):
                regs, flags = g.state()
                regs["rax"], regs["rcx"] = a, b
                add(fam, alu(name, "rax", {"reg": "rcx"}), (regs, flags))
    for _ in range(100):
        add("test", {"op": "Test", "dst": g.reg(), "src": {"reg": g.reg()}})
    for _ in range(60):
        add("test", {"op": "Test", "dst": g.reg(), "src": {"imm": g.imm()}})
    for _ in range(120):
        add("neg", {"op": "Neg", "dst": g.reg()})
    for v in (0, 1, 0x8000000000000000, M64, 0x7FFFFFFFFFFFFFFF, 0x10, 0xF):
        regs, flags = g.state()
        regs["rax"] = v
        add("neg", {"op": "Neg", "dst": "rax"}, (regs, flags))
    for _ in range(150):
        add("imul", {"op": "Imul", "dst": g.reg(), "src": {"reg": g.reg()}})
    for _ in range(80):
        add("imul", {"op": "Imul", "dst": g.reg(), "src": {"imm": g.imm()}})
    for _ in range(200):
        add("mul", {"op": "Mul", "src": g.reg()})
    for op in ("Div", "Idiv"):
        for k in range(250):
            regs, flags = g.state()
            src = g.reg()
            mode = k % 5
            if mode == 2 and src not in ("rax", "rdx"):  # divisor zero
                regs[src] = 0
            if mode == 3 and src not in ("rax", "rdx"):  # small divisors
                regs[src] = g.rng.choice([1, 2, 3, 7, 10, M64, (-2) & M64, (-7) & M64, 0x8000000000000000])
            if mode in (0, 3, 4):  # a dividend whose quotient fits, as the code generators make it
                if op == "Idiv":
                    regs["rdx"] = M64 if regs["rax"] >> 63 else 0
                elif src != "rdx" and regs[src] != 0:
                    regs["rdx"] = g.rng.randrange(regs[src])
            # mode 1: rdx as drawn, so most of them fault
            add(op.lower(), {"op": op, "src": src}, (regs, flags))
        regs, flags = g.state()
        regs.update(rax=0x8000000000000000, rdx=M64, rcx=M64)
        add(op.lower(), {"op": op, "src": "rcx"}, (regs, flags))
    counts = [0, 1, 2, 3, 7, 8, 31, 32, 33, 62, 63, 64, 65, 127, 128, 255]
    for name in ("Shl", "Shr", "Sar"):
        fam = name.lower()
        for _ in range(100):
            regs, flags = g.state()
            if g.rng.randrange(2):
                regs["rcx"] = (regs["rcx"] & ~0xFF) | g.rng.choice(counts)
            add(fam, {"op": "Shift", "shift": name, "dst": g.reg()}, (regs, flags))
        for c in counts:
            add(fam, {"op": "ShiftImm", "shift": name, "dst": g.reg(), "imm": c})
        for _ in range(60):
            add(fam, {"op": "ShiftImm", "shift": name, "dst": g.reg(), "imm": g.rng.randrange(256)})
    for c in CONDITIONS:
        for bits in range(32):  # every combination of CF ZF SF OF PF
            regs, flags = g.state()
            flags.update(cf=bits & 1, zf=bits >> 1 & 1, sf=bits >> 2 & 1, of=bits >> 3 & 1, pf=bits >> 4 & 1)
            add("setcc", {"op": "Set", "cond": c, "dst": g.reg()}, (regs, flags))
            regs, flags = g.state()
            flags.update(cf=bits & 1, zf=bits >> 1 & 1, sf=bits >> 2 & 1, of=bits >> 3 & 1, pf=bits >> 4 & 1)
            add("cmov", {"op": "Cmov", "cond": c, "dst": g.reg(), "src": g.reg()}, (regs, flags))
    return fams




def new_family_cases(g):
    """The families added in wave 3: mov movabs cqo zeroextend signextend rorx bits, and divfit/idivfit
    (divisions inside the A64 lowering's contract)."""
    fams = {}

    def add(fam, insn, state=None):
        regs, flags = state or g.state()
        fams.setdefault(fam, []).append((insn, regs, flags))

    def move_reg():
        # rsp in about one case in ten: the lowering has its own path for sp (readable, writable and
        # written through x16, and mov to and from sp), which the older families never reach.
        return "rsp" if g.rng.randrange(10) == 0 else g.reg()

    for _ in range(110):
        add("mov", {"op": "Mov", "dst": move_reg(), "src": {"reg": move_reg()}})
    for _ in range(10):
        r = move_reg()
        add("mov", {"op": "Mov", "dst": r, "src": {"reg": r}})
    for imm in EDGE_IMMS:
        add("mov", {"op": "Mov", "dst": move_reg(), "src": {"imm": imm}})
    for _ in range(60):
        add("mov", {"op": "Mov", "dst": move_reg(), "src": {"imm": g.imm()}})
    for d in ("rsp",):  # sp from and to every path
        add("mov", {"op": "Mov", "dst": d, "src": {"reg": "rax"}})
        add("mov", {"op": "Mov", "dst": "rax", "src": {"reg": d}})
        add("mov", {"op": "Mov", "dst": d, "src": {"imm": -16}})
    shapes = [0, 1, 0xFFFF, 0x10000, 0xFFFF0000, 0xFFFF00000000, 0xFFFF000000000000, 0x0000FFFF0000FFFF,
              0x00FF00FF00FF00FF, 0x5555555555555555, 0x123456789ABCDEF0, 0xFEDCBA9876543210, 0xFFFFFFFF0000FFFF,
              0xFFFF1234FFFFFFFF, 0x8000000000000000, 0x00000001FFFFFFFF, 0xFFFFFFFE00000000, 0x7FFFFFFFFFFFFFFF,
              0xFFFFFFFFFFFFFFFF, 0xFFFFFFFF80000000, 0x0000000080000000, 0x8000000000000001, 0x0001000100010001]
    for v in EDGES + shapes:
        add("movabs", {"op": "MovAbs", "dst": move_reg(), "value": v})
    for _ in range(100):
        add("movabs", {"op": "MovAbs", "dst": move_reg(), "value": g.value()})
    for v in EDGES:
        regs, flags = g.state()
        regs["rax"] = v
        add("cqo", {"op": "Cqo"}, (regs, flags))
    for _ in range(60):
        add("cqo", {"op": "Cqo"})
    for op, fam in (("ZeroExtend", "zeroextend"), ("SignExtend", "signextend")):
        for w in (8, 16, 32, 64):
            for _ in range(36):
                add(fam, {"op": op, "dst": move_reg(), "width": w})
            for v in (0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0x7FFFFFFF, 0x80000000, M64):
                regs, flags = g.state()
                r = g.reg()
                regs[r] = (g.rng.getrandbits(64) & ~((1 << w) - 1) | v) & M64 if w < 64 else v
                add(fam, {"op": op, "dst": r, "width": w}, (regs, flags))
    counts = [0, 1, 2, 31, 32, 33, 63, 64, 65, 127, 128, 255]
    for c in counts:
        add("rorx", {"op": "Rorx", "dst": move_reg(), "imm": c})
    for _ in range(100):
        add("rorx", {"op": "Rorx", "dst": move_reg(), "imm": g.rng.randrange(256)})
    for name in ("Popcnt", "Lzcnt", "Tzcnt"):
        for _ in range(60):
            add("bits", {"op": "Bits", "bits": name, "dst": move_reg(), "src": move_reg()})
        for v in (0, 1, 2, 0x8000000000000000, M64, 0x10, 0xF0, 0x100000000, 0x5555555555555555):
            regs, flags = g.state()
            s = g.reg()
            regs[s] = v
            add("bits", {"op": "Bits", "bits": name, "dst": g.reg(), "src": s}, (regs, flags))
        for _ in range(6):
            r = g.reg()
            add("bits", {"op": "Bits", "bits": name, "dst": r, "src": r})
    # Divisions inside the lowering's contract (encode.rt: rdx holds only the extension of rax, the
    # divisor is not 0 and idiv is not MIN / -1). Most div/idiv vectors are outside it.
    for op, fam in (("Div", "divfit"), ("Idiv", "idivfit")):
        divisors = [1, 2, 3, 7, 10, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, M64, (-2) & M64, (-7) & M64,
                    0x100000000, 0xFFFFFFFF]
        for k in range(150):
            regs, flags = g.state()
            src = g.rng.choice([r for r in OPERANDS if r != "rdx"])
            if k < 3 * len(divisors):
                regs[src] = divisors[k % len(divisors)]
            if k % 7 == 0:
                regs["rax"] = g.rng.choice([0, 1, M64, 0x8000000000000000, 0x7FFFFFFFFFFFFFFF])
            if src == "rax":
                pass
            elif regs[src] == 0:
                regs[src] = 1 + g.rng.randrange(1000)
            if op == "Div":
                regs["rdx"] = 0
                if regs[src] == 0:  # src is rax and rax is 0
                    regs["rax"] = regs[src] = 5
            else:
                if src == "rax" and regs["rax"] == 0:
                    regs["rax"] = 5
                regs["rdx"] = M64 if regs["rax"] >> 63 else 0
                if regs["rax"] == 0x8000000000000000 and regs[src] == M64:
                    regs[src] = (-3) & M64
            add(fam, {"op": op, "src": src}, (regs, flags))
    return fams


def generate(args):
    g = Gen(args.seed)
    fams = family_cases(g)
    fams.update(new_family_cases(Gen(args.seed + 3)))
    if args.only:
        wanted = args.only.split(",")
        unknown = [f for f in wanted if f not in fams]
        if unknown:
            print("no family %s; the families are %s" % (", ".join(unknown), " ".join(fams)))
            return 1
        fams = {f: c for f, c in fams.items() if f in wanted}
    os.makedirs(VECTORS, exist_ok=True)
    total, total_seconds, disagreements = 0, 0.0, 0
    for fam, cases in fams.items():
        t0 = time.time()
        results, seconds = oracle.evaluate(cases, work=args.work, jobs=args.jobs, batch=args.batch)
        wall = time.time() - t0
        total_seconds += seconds
        lines = []
        bad = 0
        for k, ((insn, regs, flags), got) in enumerate(zip(cases, results)):
            line = vector("%s-%04d" % (fam, k), insn, regs, flags, got)
            diffs = compare(got, ref(insn, regs, flags))
            if diffs:
                bad += 1
                line["ref_disagrees"] = diffs
                if not args.keep_going:
                    print("model and ref disagree on %s %s:\n  %s" % (line["id"], line["asm"], "\n  ".join(diffs)))
                    print(json.dumps(line))
                    return 1
            lines.append(line)
        disagreements += bad
        with open(os.path.join(VECTORS, fam + ".jsonl"), "w") as f:
            for line in lines:
                f.write(json.dumps(line, separators=(",", ":")) + "\n")
        faults = sum(1 for l in lines if l["out"]["fault"])
        print("%-6s %4d cases (%d faults, %d disagree with ref)  antt %.1f s, wall %.1f s" % (
            fam, len(cases), faults, bad, seconds, wall))
        total += len(cases)
    print("%d cases, antt %.1f s in all: %.0f cases per minute" % (total, total_seconds, total / total_seconds * 60))
    return 1 if disagreements else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("what", choices=["facts", "all"])
    ap.add_argument("--seed", type=int, default=20261218)
    ap.add_argument("--work", default=oracle.DEFAULT_WORK)
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--batch", type=int, default=200)
    ap.add_argument("--keep-going", action="store_true")
    ap.add_argument("--only", help="with all: only these families, comma-separated (the others' files stay)")
    args = ap.parse_args()
    failures, lines = check_facts(args.work)
    os.makedirs(VECTORS, exist_ok=True)
    with open(os.path.join(VECTORS, "facts.jsonl"), "w") as f:
        for line in lines:
            f.write(json.dumps(line, separators=(",", ":")) + "\n")
    if failures:
        return 1
    if args.what == "all":
        return generate(args)
    return 0


if __name__ == "__main__":
    sys.exit(main())
