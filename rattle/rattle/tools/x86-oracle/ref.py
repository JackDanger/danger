# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""An independent reference, written from the Intel SDM, for the instructions that gen_vectors.py
covers. It is not the oracle: gen_vectors.py compares the model's answers with it, so that a fault in
either (or in the driver that talks to the model) shows as a disagreement.

`ref(insn, regs, flags)` returns the same shape as oracle.merge: {"fault", "regs", "flags",
"undefined"}, with every register in "regs".
"""

from oracle import CONDITIONS, FLAGS, REGS


def mask(n):
    return (1 << n) - 1


def msb(x, n):
    return (x >> (n - 1)) & 1


def sext(x, n):
    x &= mask(n)
    return x - (1 << n) if msb(x, n) else x


def parity(x):
    return 1 if bin(x & 0xFF).count("1") % 2 == 0 else 0


def result_flags(x, n):
    return {"pf": parity(x), "zf": int(x & mask(n) == 0), "sf": msb(x, n)}


def write(regs, r, v, n):
    """A write of width n: 32 bits clear the upper half, 8 and 16 keep the other bits."""
    if n >= 32:
        regs[r] = v & mask(n)
    else:
        regs[r] = (regs[r] & ~mask(n) & mask(64)) | (v & mask(n))


def operand(regs, src, n):
    if "reg" in src:
        return regs[src["reg"]] & mask(n)
    return src["imm"] & mask(n)  # sign-extended to the width


def holds(f, c):
    name = CONDITIONS[c][0]
    return {
        "overflow": f["of"], "noOverflow": not f["of"],
        "below": f["cf"], "aboveOrEqual": not f["cf"],
        "equal": f["zf"], "notEqual": not f["zf"],
        "belowOrEqual": f["cf"] or f["zf"], "above": not (f["cf"] or f["zf"]),
        "negative": f["sf"], "nonNegative": not f["sf"],
        "parityEven": f["pf"], "parityOdd": not f["pf"],
        "less": f["sf"] != f["of"], "greaterOrEqual": f["sf"] == f["of"],
        "lessOrEqual": f["zf"] or f["sf"] != f["of"], "greater": (not f["zf"]) and f["sf"] == f["of"],
    }[name]


def add_like(a, b, carry, n, subtract):
    if subtract:
        x = (a - b - carry) & mask(n)
        cf = int(a < b + carry)
        of = msb((a ^ b) & (a ^ x), n)
    else:
        x = (a + b + carry) & mask(n)
        cf = int(a + b + carry > mask(n))
        of = msb((a ^ x) & (b ^ x), n)
    f = {"cf": cf, "of": of, "af": ((a ^ b ^ x) >> 4) & 1}
    f.update(result_flags(x, n))
    return x, f


def ref(insn, regs_in, flags_in):
    regs = dict(regs_in)
    flags = dict(flags_in)
    undefined = []
    op = insn["op"]
    n = insn.get("width", 64)
    if op == "Alu":
        name, dst = insn["alu"], insn["dst"]
        a, b = regs[dst] & mask(n), operand(regs, insn["src"], n)
        if name in ("Add", "Sub", "Adc", "Sbb", "Cmp"):
            carry = flags["cf"] if name in ("Adc", "Sbb") else 0
            x, f = add_like(a, b, carry, n, name in ("Sub", "Sbb", "Cmp"))
            flags.update(f)
            if name != "Cmp":
                write(regs, dst, x, n)
        else:
            x = {"And": a & b, "Or": a | b, "Xor": a ^ b}[name]
            write(regs, dst, x, n)
            flags.update(result_flags(x, n), cf=0, of=0)
            undefined = ["af"]
    elif op == "Test":
        x = regs[insn["dst"]] & operand(regs, insn["src"], n)
        flags.update(result_flags(x, n), cf=0, of=0)
        undefined = ["af"]
    elif op == "Neg":
        a = regs[insn["dst"]] & mask(n)
        x, f = add_like(0, a, 0, n, True)
        write(regs, insn["dst"], x, n)
        flags.update(f)
    elif op == "Imul":
        dst, src = insn["dst"], insn["src"]
        a = sext(regs[dst], n)
        b = sext(regs[src["reg"]], n) if "reg" in src else sext(src["imm"], n)
        p = a * b
        x = p & mask(n)
        write(regs, dst, x, n)
        flags["cf"] = flags["of"] = int(sext(x, n) != p)
        undefined = ["pf", "af", "zf", "sf"]
    elif op in ("Mul", "ImulWide"):
        assert n == 64
        a, b = regs["rax"], regs[insn["src"]]
        if op == "ImulWide":
            p = sext(a, 64) * sext(b, 64)
            over = int(sext(p, 64) != p)
        else:
            p = a * b
            over = int(p >> 64 != 0)
        regs["rax"], regs["rdx"] = p & mask(64), (p >> 64) & mask(64)
        flags["cf"] = flags["of"] = over
        undefined = ["pf", "af", "zf", "sf"]
    elif op in ("Div", "Idiv"):
        assert n == 64
        dividend = (regs["rdx"] << 64) | regs["rax"]
        divisor = regs[insn["src"]]
        if divisor == 0:
            return {"fault": "#DE"}
        if op == "Div":
            q, r = divmod(dividend, divisor)
            if q > mask(64):
                return {"fault": "#DE"}
        else:
            a, b = sext(dividend, 128), sext(divisor, 64)
            q = abs(a) // abs(b)
            if (a < 0) != (b < 0):
                q = -q
            r = a - q * b
            if not -(1 << 63) <= q < (1 << 63):
                return {"fault": "#DE"}
        regs["rax"], regs["rdx"] = q & mask(64), r & mask(64)
        undefined = list(FLAGS)
    elif op in ("Shift", "ShiftImm"):
        dst, name = insn["dst"], insn["shift"]
        count = regs["rcx"] if op == "Shift" else insn["imm"]
        k = count & (0x3F if n == 64 else 0x1F)
        a = regs[dst] & mask(n)
        if k != 0:
            if name == "Shl":
                x = (a << k) & mask(n)
                cf = (a >> (n - k)) & 1 if k <= n else 0
                of = msb(x, n) ^ cf
            elif name == "Shr":
                x = a >> k
                cf = (a >> (k - 1)) & 1
                of = msb(a, n)
            else:
                x = (sext(a, n) >> k) & mask(n)
                cf = (sext(a, n) >> (k - 1)) & 1
                of = 0
            write(regs, dst, x, n)
            flags.update(result_flags(x, n), cf=cf, of=of)
            undefined = ["af"] + (["of"] if k != 1 else [])
            if k > n:  # only for 8 and 16 bits
                undefined.append("cf")
    elif op == "Set":
        write(regs, insn["dst"], int(bool(holds(flags, insn["cond"]))), 8)
    elif op == "Cmov":
        dst = insn["dst"]
        v = regs[insn["src"]] if holds(flags, insn["cond"]) else regs[dst]
        write(regs, dst, v, n)
    elif op == "Mov":
        src = insn["src"]
        v = regs[src["reg"]] if "reg" in src else src["imm"] & mask(64)  # imm32 sign-extended
        write(regs, insn["dst"], v, n)
    elif op == "MovAbs":
        regs[insn["dst"]] = insn["value"] & mask(64)
    elif op == "Cqo":
        regs["rdx"] = mask(64) if msb(regs["rax"], 64) else 0
    elif op == "ZeroExtend":
        # movzx r32, r8/r16 or mov r32, r32 (both clear bits 32-63); 64 bits is mov r64, r64.
        r = insn["dst"]
        regs[r] &= mask(n)
    elif op == "SignExtend":
        # movsx r64, r8/r16 or movsxd r64, r32; 64 bits is mov r64, r64.
        r = insn["dst"]
        regs[r] = sext(regs[r], n) & mask(64)
    elif op == "Rorx":  # rorx r, r, imm8: the count is taken mod 64; no flag changes
        assert n == 64
        r, k = insn["dst"], insn["imm"] & 0x3F
        a = regs[r]
        regs[r] = ((a >> k) | (a << (64 - k))) & mask(64) if k else a
    elif op == "Bits":  # popcnt, lzcnt, tzcnt r64, r64
        a = regs[insn["src"]]
        name = insn["bits"]
        if name == "Popcnt":
            x = bin(a).count("1")
            flags.update(cf=0, pf=0, af=0, sf=0, of=0, zf=int(a == 0))
        else:
            if name == "Lzcnt":
                x = 64 - a.bit_length()
            else:
                x = 64 if a == 0 else (a & -a).bit_length() - 1
            flags.update(cf=int(a == 0), zf=int(x == 0))
            undefined = ["pf", "af", "sf", "of"]
        regs[insn["dst"]] = x
    else:
        raise ValueError("no reference for %r" % op)
    out_flags = {f: int(flags[f]) for f in FLAGS if f not in undefined}
    return {"fault": None, "regs": {r: regs[r] for r in REGS}, "flags": out_flags,
            "undefined": sorted(undefined, key=FLAGS.index)}
