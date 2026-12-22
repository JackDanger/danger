// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! In a chain of one associative operation, the operands that arrive late go last. `arrivals` says
//! which. Each step is `(x op y) op z = (x op z) op y`.

pub mod arrivals;
mod costs;
mod order;

ghost { from Rattle.simplify.specs.Walk.Reading use Associates, TopOf };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Both as Both_, Live, Valued, WalkOk, out_of, word_of
};
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use On };

use crate::walk::arith;
use crate::walk::state::{Dest, Walk};
use crate::walk::tables::values::def;
use costs::associates;
use machine::Size;
use mid::{BinOp, Inst, Operand, REGS, Reg};
use mid_func::operand::is_imm;
use shallow::FixedStack;

const MAX_DEPTH: usize = 4;

/// A link as `rest op last`, where `last` is its later operand.
#[derive(Clone, Copy)]
struct Top {
    rest: Operand,
    last: Operand,
}

/// A register that this walk made is no operand of the search's.
fn lateness(w: &Walk, a: Operand) -> u32 {
    match a {
        Operand::Reg { reg } if (reg.id as usize) < w.f.nregs => w.t.arrivals.lateness(reg),
        _ => 0,
    }
}

/// Whether the search marked the operand as a link with one reader, or this walk made it.
fn is_link(w: &Walk, a: Operand) -> bool {
    match a {
        Operand::Reg { reg } => {
            reg.id as usize >= w.f.nregs
                || (w.t.arrivals.is_marked(reg) && w.t.arrivals.is_inner(a))
        }
        Operand::Imm { .. } => false,
    }
}

fn top_of(w: &Walk, op: BinOp, s: Size, a: Operand) -> Option<Top>
    requires { WalkOk w.now × Live (out_of w.now) a × Associates op }
    ensures { TopOf w.now op s a result }
{
    let Inst::Bin {
        op: own,
        s: size,
        lhs,
        rhs,
        ..
    } = def(w.out, &w.t.values, a)
    else {
        return None;
    };
    if own != op || size != s || !is_link(w, a) {
        return None;
    }
    let is_left = lateness(w, lhs) > lateness(w, rhs);
    let (rest, last) = if is_left { (rhs, lhs) } else { (lhs, rhs) };
    Some(Top { rest, last })
}

/// How late the operand is, or its last operand if it is a link.
fn late_end(w: &Walk, op: BinOp, s: Size, a: Operand) -> u32
    requires { WalkOk w.now × Live (out_of w.now) a × Associates op }
{
    match top_of(w, op, s, a) {
        Some(t) => lateness(w, t.last),
        None => lateness(w, a),
    }
}

/// The link that writes `a`, if its last operand is later than the end of `other`.
fn later_top(w: &Walk, op: BinOp, s: Size, a: Operand, other: Operand) -> Option<Top>
    requires { WalkOk w.now × Live (out_of w.now) a × Live (out_of w.now) other × Associates op }
    ensures { TopOf w.now op s a result }
{
    let t = top_of(w, op, s, a)?;
    if lateness(w, t.last) > late_end(w, op, s, other) {
        Some(t)
    } else {
        None
    }
}

/// Whether `b` goes first: `a` is a number, or `b` came from a phi, whose register the result may
/// take.
fn turns(w: &Walk, a: Operand, b: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) b }
{
    let from_phi = match def(w.out, &w.t.values, b) {
        Inst::Move {
            src: Operand::Reg { reg },
            ..
        } => (reg.id as usize) < REGS && w.roles.is_phi(reg),
        _ => false,
    };
    is_imm(a) || from_phi
}

fn number_last(w: &mut Walk, dest: Dest, op: BinOp, s: Size, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) a
        × Live (out_of w.old) b
        × Associates op
    }
    ensures { Valued w.old w.new dest (Both_ a b) (word_of (On s op a b)) result }
{
    if turns(w, a, b) {
        arith::plain(w, dest, op, s, b, a)
    } else {
        arith::plain(w, dest, op, s, a, b)
    }
}

/// `a op b`. Late operands come off the ends of both, and are joined last, in reverse order.
fn placed(w: &mut Walk, dest: Dest, op: BinOp, s: Size, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) a
        × Live (out_of w.old) b
        × Associates op
    }
    ensures { Valued w.old w.new dest (Both_ a b) (word_of (On s op a b)) result }
{
    let (mut x, mut y) = (a, b);
    let mut late = FixedStack::<Operand, MAX_DEPTH>::new();
    for counter in 0..MAX_DEPTH {
        if let Some(t) = later_top(w, op, s, x, y) {
            late.push(t.last);
            x = t.rest;
        } else if let Some(t) = later_top(w, op, s, y, x) {
            late.push(t.last);
            y = t.rest;
        } else {
            break;
        }
    }
    while let Some(last) = late.pop() {
        x = number_last(w, Dest::Fresh, op, s, x, y);
        y = last;
    }
    number_last(w, dest, op, s, x, y)
}

/// `a op b` for the line that writes `dst`.
pub fn bin(w: &mut Walk, dst: Reg, op: BinOp, s: Size, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) (Dest.Reg dst)
        × Live (out_of w.old) a
        × Live (out_of w.old) b
    }
    ensures { Valued w.old w.new (Dest.Reg dst) (Both_ a b) (word_of (On s op a b)) result }
{
    let dest = Dest::Reg { reg: dst };
    if w.t.arrivals.is_marked(dst) && associates(op) {
        placed(w, dest, op, s, a, b)
    } else {
        arith::bin(w, dest, op, s, a, b)
    }
}
