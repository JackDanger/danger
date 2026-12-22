// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two neighboring lines that work on the two words of a vector register, and become one piece of
//! code.

ghost { from Rattle.select_base.specs.Joints use Describes, Joined };
ghost { from Rattle.select_base.specs.Steps use IsPlain, PairAt, PairEnds, PairHere };
ghost {
  from Rattle.select_base.specs.Views use
    Did, PairSelected, Ready as Ready_, RegOk, mid_block, tables
};
ghost { from Rattle.select_base.specs.Words use JointAt, PutBoth };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::chip::{Chip, Joins};
use crate::cx::CxOf;
use crate::joints::{Joint, joins, joint_of};
use crate::{defs, live};
use machine::Vreg;
use mid::{BinOp, Inst, Reg};
use mid_func::regs;
use mid_pairs::insts;
use mid_pairs::insts::Output;

fn is_call(inst: &Inst) -> bool
    ensures { result ≡ false → IsPlain inst.now }
{
    match *inst {
        Inst::Call { .. } => true,
        _ => false,
    }
}

/// Whether the line is the upper half of a signed product that a test for overflow took, so that
/// the lower half alone is left.
fn is_unread_high<S: Chip>(cx: &CxOf<S>, inst: &Inst) -> bool
    requires ready { Ready_ S-Chip.chip cx.now }
{
    match *inst {
        Inst::Bin {
            op: BinOp::MulHighSigned,
            dst,
            ..
        } if (dst.id as usize) < cx.f.nregs => cx.s.dies(cx.block, dst),
        _ => false,
    }
}

/// What the current instruction and the one before it do together.
pub fn joint_here<S: Joins>(cx: &CxOf<S>) -> Joint
    requires ready_at {
        Ready_ S-Chip.chip cx.now × (cx.now.at < cx.now.first + (mid_block cx.now).insts.len)
    }
    ensures { cx.now.first < cx.now.at → JointAt cx.now result }
{
    if cx.at == cx.first {
        return Joint::Apart;
    }
    let first = cx.f.insts[cx.at as usize - 1];
    joint_of(cx.f, first, cx.f.insts[cx.at as usize])
}

/// Whether the two go together, where `joint` is what they do.
pub fn end_here<S: Joins>(cx: &mut CxOf<S>, joint: Joint) -> bool
    requires ready_at {
        Ready_ S-Chip.chip cx.old × (cx.old.at < cx.old.first + (mid_block cx.old).insts.len)
    }
    ensures {
        Did S-Chip.chip cx.old cx.new []
        × ((tables cx.new).nreads ≡ (tables cx.old).nreads)
        × (T result → PairEnds cx.old)
        × (T result → Joined joint)
    }
{
    if cx.at == cx.first {
        return false;
    }
    let first = &cx.f.insts[cx.at as usize - 1];
    let second = &cx.f.insts[cx.at as usize];
    if is_call(first) || is_call(second) || !joins(joint) {
        return false;
    }
    if is_unread_high(cx, second) {
        return false;
    }
    let Output::Written { reg } = insts::output_of(first) else {
        return true;
    };
    // One instruction reads before it writes, so `second` may not read what `first` writes. Two
    // dead lines are left to `instruction`, which drops each.
    regs::reads(cx.f, second, &mut cx.s.list);
    !defs::listed(&cx.s.list, reg) && (live::is_needed(cx) || !cx.s.dies(cx.block, reg))
}

/// Selects both, and steps back to the first.
pub fn select<S: Joins>(cx: &mut CxOf<S>, joint: Joint)
    requires ready_pair_no_reads {
        Ready_ S-Chip.chip cx.old × PairEnds cx.old × ((tables cx.old).nreads ≡ 0)
    }
    requires joined { JointAt cx.old joint × Joined joint }
    ensures { PairAt S-Chip.chip cx.old cx.new }
{
    live::kill_writes(cx);
    cx.at -= 1;
    live::kill_writes(cx);
    let first = &cx.f.insts[cx.at as usize];
    let second = &cx.f.insts[cx.at as usize + 1];
    pair(cx, first, second, joint);
}

fn put_two<S: Chip>(cx: &mut CxOf<S>, low: Reg, high: Reg, src: Vreg)
    requires ready_regs { Ready_ S-Chip.chip cx.old × RegOk cx.old low × RegOk cx.old high }
    ensures { PutBoth S-Chip.chip cx.old cx.new low high src }
{
    let dst = cx.def_pair(low, high);
    cx.move_xmm(dst, src);
}

/// The code for two lines, which do what `joint` says.
pub fn pair<S: Joins>(cx: &mut CxOf<S>, first: &Inst, second: &Inst, joint: Joint)
    requires ready_pair { Ready_ S-Chip.chip cx.old × PairHere cx.old first.now second.now }
    requires joined { Describes first.now second.now joint × Joined joint }
    ensures { PairSelected S-Chip.chip cx.old cx.new first.now second.now }
{
    match joint {
        Joint::Load { low, high, addr } => S::load_both(cx, low, high, addr),
        Joint::Store { addr, low, high } => S::store_both(cx, addr, low, high),
        Joint::Move { low, high, from } => {
            let both = S::moved(cx, from.lhs, from.rhs);
            put_two(cx, low, high, both);
        }
        Joint::Lanes {
            op,
            w,
            low,
            high,
            of_low,
            of_high,
        } => {
            let both = S::together(cx, op, w, of_low, of_high);
            put_two(cx, low, high, both);
        }
        Joint::Picks {
            low,
            high,
            for_low,
            for_high,
        } => {
            let both = S::picked(cx, for_low, for_high);
            put_two(cx, low, high, both);
        }
        Joint::Product {
            signed,
            low,
            high,
            of,
        } => S::product(cx, signed, low, high, of),
        Joint::Block {
            op,
            low,
            high,
            a,
            b,
            c,
        } => {
            let both = S::block(cx, op, a, b, c);
            put_two(cx, low, high, both);
        }
        Joint::Carried {
            less,
            sum,
            carry,
            a,
            b,
            c,
        } => S::carried(cx, less, sum, carry, a, b, c),
        Joint::Apart => unreachable!(),
    }
}
