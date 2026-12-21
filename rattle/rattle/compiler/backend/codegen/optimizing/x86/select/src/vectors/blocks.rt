// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lines on both words of their operands.

ghost { from Rattle.mid.types use Inst as MidInst };
ghost { from Rattle.select_base.specs.Joints use BothOk };
ghost { from Rattle.select_base.specs.Views use RegOk };
ghost { from Rattle.select_base.specs.Words use Blocked };
ghost { from Rattle.x64_select.specs.At use LineSelected, Ready as Ready_ };
ghost { from Rattle.x64_select.specs.Words use FusedLanes };
ghost { from Rattle.x64_select_theory.specs.Chip use chip };

use crate::cx;
use crate::cx::Cx;
use crate::vectors::words;
use machine::Vreg;
use mid::{BlockOp, Both, Reg};
use mid_func::operand::reg;
use select_base::words::two;
use x64::{Mix, Op, Xm};

/// A new register with what the operation makes of the three.
pub fn fused(cx: &mut Cx, f: Mix, first: Vreg, src: Vreg, sum: Vreg) -> Vreg
    requires { Ready_ cx.old }
    ensures { FusedLanes cx.old cx.new result f first src sum }
{
    let dst = cx.fresh_xmm();
    cx.move_xmm(dst, sum);
    cx.op(Op::MixLanes {
        f,
        dst,
        first,
        src: Xm::Xmm { xmm: src },
    });
    dst
}

pub fn block(cx: &mut Cx, op: BlockOp, a: Both, b: Both, c: Both) -> Vreg
    requires { Ready_ cx.old × BothOk cx.old a × BothOk cx.old b × BothOk cx.old c }
    ensures { Blocked chip cx.old cx.new result op a b c }
{
    let first = two(cx, reg(a.low), reg(a.high));
    let src = two(cx, reg(b.low), reg(b.high));
    match op {
        BlockOp::FusedSingles => {
            let sum = two(cx, reg(c.low), reg(c.high));
            fused(cx, Mix::Singles, first, src, sum)
        }
        BlockOp::FusedDoubles => {
            let sum = two(cx, reg(c.low), reg(c.high));
            fused(cx, Mix::Doubles, first, src, sum)
        }
    }
}

/// One word of the result, for a register that has no mate.
pub fn alone(cx: &mut Cx, op: BlockOp, high: bool, to: Reg, a: Both, b: Both, c: Both)
    requires {
        Ready_ cx.old × RegOk cx.old to × BothOk cx.old a × BothOk cx.old b × BothOk cx.old c
    }
    ensures { LineSelected cx.old cx.new (MidInst.Block op high to a b c) }
{
    let both = block(cx, op, a, b, c);
    let word = if high {
        words::high_word(cx, both)
    } else {
        both
    };
    cx::move_result_xmm(cx, to, word);
}
