#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Negative control for the replay: each mutation plants one bug in a scratch copy of lower.c (the
lowering) or of the crate's tests/ref/ref.c (the flag tracker), and the replay of every vector file
must then report a mismatch (exit 1). A mutation that still passes means the vectors or the
comparison miss that kind of bug.

    mutate.py [--out DIR]
"""

import argparse
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
RATTLE = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
REF = os.path.join(RATTLE, "compiler/backend/arm64/assembler/tests/ref/ref.c")
A64 = os.path.join(RATTLE, "tools/arm64-port/P3.2/ref.c")
INCLUDE_REF = '#include "../../../compiler/backend/arm64/assembler/tests/ref/ref.c"'
INCLUDE_A64 = '#include "../../../../../../tools/arm64-port/P3.2/ref.c"'

# (file, old, new, what it breaks)
MUTATIONS = [
    ("lower", "  if (l != Ands) {", "  if (0) {", "or/xor without the tst: flags of the previous op"),
    ("lower", "bool add = adding == (n >= 0);", "bool add = adding;", "negative immediates add instead of subtract"),
    ("lower", "Flags after = adding ? KAddLike : KSubLike;", "Flags after = adding ? KSubLike : KAddLike;",
     "add/sub carry polarity swapped in the tracker state"),
    ("lower", "case Sar: put(out, asr_imm(X, rd, rn, by)); break;", "case Sar: put(out, lsr_imm(X, rd, rn, by)); break;",
     "sar by an immediate as lsr"),
    ("lower", "put(out, bfi(X, rd, OPERAND, 0, 8));", "put(out, bfi(X, rd, OPERAND, 0, 16));",
     "set writes 16 bits, not the low byte"),
    ("lower", "Umulh, TEMP, number(Rax), rm, ZR", "Smulh, TEMP, number(Rax), rm, ZR", "mul's high half signed"),
    ("lower", "is_signed ? Sdiv : Udiv", "is_signed ? Udiv : Udiv", "idiv as udiv"),
    ("lower", "u32 by = count & 63;", "u32 by = count & 31;", "shift counts mod 32"),
    ("lower", "put(out, ror_imm(X, rd, rn, count & 63));", "put(out, ror_imm(X, rd, rn, count & 31));",
     "rorx counts mod 32"),
    ("lower", "put(out, ror_imm(X, rd, rn, count & 63));",
     "put(out, ror_imm(X, rd, rn, count & 63));\n  put(out, logic_reg(X, Ands, false, ZR, rd, rd, Lsl, 0));",
     "rorx clobbers NZCV while the tracker keeps its state"),
    ("lower", "put(out, sbfx(X, rd, rn, 0, bits_of(width)));", "put(out, ubfx(X, rd, rn, 0, bits_of(width)));",
     "sign-extend as zero-extend"),
    ("lower", "case ICqo: put(out, asr_imm(X, number(Rdx), number(Rax), 63)); return;",
     "case ICqo: put(out, asr_imm(X, number(Rdx), number(Rax), 62)); return;", "cqo shifts by 62"),
    ("lower", "case Lzcnt: put(out, one_source(X, Clz, rd, rn)); break;",
     "case Lzcnt: put(out, one_source(X, Cls, rd, rn)); break;", "lzcnt as cls"),
    ("lower", "      put(out, add_bytes(VTEMP, VTEMP));\n", "", "popcount without addv"),
    ("lower", "put(out, select_(X, Csel, rd, rm, rn, c));", "put(out, select_(X, Csel, rd, rn, rm, c));",
     "cmov operands swapped"),
    ("lower", "case SrcImm: set_constant(out, r, extended(src.imm)); return;",
     "case SrcImm: set_constant(out, r, (u64)(u32)src.imm); return;", "mov r, imm32 zero-extends"),
    ("lower", "put(out, mov_reg(X, number(r), number(src.reg)));", "put(out, mov_reg(X, number(src.reg), number(r)));",
     "mov r, r copies the wrong way"),
    ("lower", "    put(out, mov_sp(X, SP, TEMP));\n", "", "a write of rsp never reaches sp (written emits nothing)"),
    ("lower", "put(out, mov_sp(X, scratch, SP));", "put(out, mov_reg(X, scratch, SP));",
     "rsp read through orr, which reads xzr"),
    ("ref", "case Below: return inverse ? Lo : Hs;", "case Below: return inverse ? Hs : Lo;",
     "tracker: Below with the wrong polarity"),
    ("ref", "    if (*flags != want) flags_invert_carry(out, flags);\n", "",
     "tracker: no CFINV before adc/sbb with the other polarity"),
    ("ref", "(condition == BelowOrEqual || condition == Above)", "(condition == Above)",
     "tracker: no CFINV before BelowOrEqual after add/logic"),
    ("ref", "    if (*flags == KLogic) *flags = KAddLike;\n", "    if (*flags == KLogic) *flags = KSubLike;\n",
     "tracker: Logic's carry read as inverted"),
]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", default="/Volumes/StorSSD/rattle/scratch/w3-oracle/mutate")
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    lower_src = open(os.path.join(HERE, "lower.c")).read()
    ref_src = open(REF).read()
    assert INCLUDE_REF in lower_src and INCLUDE_A64 in ref_src
    caught = 0
    for k, (which, old, new, what) in enumerate(MUTATIONS):
        d = os.path.join(args.out, "m%02d" % k)
        os.makedirs(d, exist_ok=True)
        ref_text = ref_src.replace(INCLUDE_A64, '#include "%s"' % A64)
        lower_text = lower_src
        if which == "ref":
            assert ref_text.count(old) == 1, (k, old)
            ref_text = ref_text.replace(old, new)
        else:
            assert lower_text.count(old) == 1, (k, old)
            lower_text = lower_text.replace(old, new)
        with open(os.path.join(d, "ref.c"), "w") as f:
            f.write(ref_text)
        with open(os.path.join(d, "lower.c"), "w") as f:
            f.write(lower_text.replace(INCLUDE_REF, '#include "%s"' % os.path.join(d, "ref.c")))
        env = dict(os.environ, REPLAY_LOWER=os.path.join(d, "lower.c"), REPLAY_OUT=d)
        p = subprocess.run([os.path.join(HERE, "run.sh"), "--quiet"], env=env, capture_output=True, text=True)
        last = (p.stdout.strip().splitlines() or [p.stderr.strip()[-300:]])[-1]
        ok = p.returncode == 1
        caught += ok
        print("%-7s m%02d %-58s exit %d: %s" % ("caught" if ok else "MISSED", k, what, p.returncode, last))
    print("%d/%d mutations caught" % (caught, len(MUTATIONS)))
    return 0 if caught == len(MUTATIONS) else 1


if __name__ == "__main__":
    sys.exit(main())
