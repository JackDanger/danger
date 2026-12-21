// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop that takes a part from a total at each turn adds the part's negation until the last walk,
//! since lanes gather sums and not differences.

ghost { from Rattle.mid.types use BinOp };
ghost { from Rattle.simplify.specs.Rules.Drained use Negation };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Both as Both_, Live, Readable as Readable_, Valued, WalkOk, out_of, word_of
};
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use On };
ghost { from RattleLemmas.Options use IfSome };

use crate::blocks::row_in;
use crate::walk::arith;
use crate::walk::bytes::masks;
use crate::walk::deciding::cheaper::is_local;
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::values::{Values, def, resolved};
use machine::Size;
use mid::{BLOCKS, BinOp, Func, Inst, Operand, REGS, Reg, Term};
use mid_func::operand::{imm, reg, same};

/// A longer turn is left as it is.
const MAX_ROWS: u32 = 40;

fn goes_round(w: &Walk) -> bool {
    let block = w.f.blocks[w.block.id as usize % BLOCKS];
    match block.term {
        Term::Branch { yes, no, .. } => yes.id == w.block.id || no.id == w.block.id,
        _ => false,
    }
}

/// Whether the line reads the register otherwise than by a move.
fn works_on(inst: Inst, r: Reg) -> bool {
    match inst {
        Inst::Move { .. } | Inst::Nop | Inst::Load { .. } => false,
        Inst::Bin { lhs, rhs, .. } => same(lhs, reg(r)) || same(rhs, reg(r)),
        Inst::Zext { src, .. } | Inst::Sext { src, .. } | Inst::Un { src, .. } => src.id == r.id,
        _ => true,
    }
}

/// Whether `total` is what the turn before left, `dst` goes to the next turn in its place, and no
/// other line works on `dst`.
fn is_total(w: &Walk, dst: Reg, total: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) total }
{
    let Inst::Move {
        src: Operand::Reg { reg: phi },
        ..
    } = def(w.out, &w.t.values, total)
    else {
        return false;
    };
    let insts = w.f.blocks[w.block.id as usize % BLOCKS].insts;
    if phi.id as usize >= REGS || !w.roles.is_phi(phi) || insts.len > MAX_ROWS || !goes_round(w) {
        return false;
    }
    let mut is_handed_on = false;
    for k in 0..insts.len {
        let inst = row_in(w.f, insts, k);
        if let Inst::Move { dst: to, src } = inst {
            is_handed_on |= to.id == phi.id && same(src, reg(dst));
        }
        if works_on(inst, dst) {
            return false;
        }
    }
    is_handed_on
}

/// The `x` of an operand that is `0 - x`.
fn taken(out: &Func, v: &Values, s: Size, a: Operand) -> Option<Operand>
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { IfSome result (Negation out.now v.now s a) }
{
    let Inst::Bin {
        op: BinOp::Sub,
        s: size,
        lhs,
        rhs,
        ..
    } = def(out, v, a)
    else {
        return None;
    };
    if size == s && same(resolved(out, v, lhs), imm(0)) {
        Some(rhs)
    } else {
        None
    }
}

fn less(w: &mut Walk, dst: Reg, s: Size, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) (Dest.Reg dst)
        × Live (out_of w.old) a
        × Live (out_of w.old) b
    }
    ensures { Valued w.old w.new (Dest.Reg dst) (Both_ a b) (word_of (On s BinOp.Sub a b)) result }
{
    if w.stage == Stage::Last || !is_local(&w.t.values, w.block, b) || !is_total(w, dst, a) {
        return masks::bin(w, dst, BinOp::Sub, s, a, b);
    }
    let negated = arith::plain(w, Dest::Fresh, BinOp::Sub, s, imm(0), b);
    arith::plain(w, Dest::Reg { reg: dst }, BinOp::Add, s, a, negated)
}

fn more(w: &mut Walk, dst: Reg, s: Size, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) (Dest.Reg dst)
        × Live (out_of w.old) a
        × Live (out_of w.old) b
    }
    ensures { Valued w.old w.new (Dest.Reg dst) (Both_ a b) (word_of (On s BinOp.Add a b)) result }
{
    let Some(part) = taken(w.out, &w.t.values, s, b) else {
        return masks::bin(w, dst, BinOp::Add, s, a, b);
    };
    if w.stage == Stage::Last {
        return masks::bin(w, dst, BinOp::Sub, s, a, part);
    }
    if is_total(w, dst, a) {
        return arith::plain(w, Dest::Reg { reg: dst }, BinOp::Add, s, a, b);
    }
    masks::bin(w, dst, BinOp::Add, s, a, b)
}

pub fn bin(w: &mut Walk, dst: Reg, op: BinOp, s: Size, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) (Dest.Reg dst)
        × Live (out_of w.old) a
        × Live (out_of w.old) b
    }
    ensures { Valued w.old w.new (Dest.Reg dst) (Both_ a b) (word_of (On s op a b)) result }
{
    match op {
        BinOp::Sub => less(w, dst, s, a, b),
        BinOp::Add => more(w, dst, s, a, b),
        _ => masks::bin(w, dst, op, s, a, b),
    }
}
