// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A sum or a difference of whole words whose test on 32 bits has passed is the one on 32 bits,
//! which the test computes or whose flags it reads.

ghost { from Rattle.mid.types use Operand };
ghost { from Rattle.simplify.specs.Rules.Exact use AsNarrow, NoBorrow, NoCarry };
ghost { from Rattle.simplify.specs.Rules.Limbing use LimbRule };
ghost { from Rattle.simplify.specs.Walk.Told use Aimed, Live, WalkOk, out_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::values::known::Truth;
use crate::walk::deciding::cheaper::is_made;
use crate::walk::deciding::conditions::unextended;
use crate::walk::deciding::gaps;
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::value_table::{Expr, Key};
use crate::walk::words::exact::Narrow;
use machine::{Size, Width};
use mid::{BinOp, Cond, Operand, Reg, Test};
use mid_func::operand::reg;

/// Whether `lhs` is known to be no less than `rhs`, on 32 bits.
fn is_no_less(w: &Walk, lhs: Operand, rhs: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) lhs × Live (out_of w.now) rhs }
    ensures { T result → NoBorrow w.now lhs rhs }
{
    let test = Test::Int {
        cond: Cond::Uge,
        w: Width::W32,
        lhs,
        rhs,
    };
    match gaps::decide(w.out, w.t, &w.analyses.dom, w.block, test) {
        Truth::Holds => true,
        _ => false,
    }
}

/// Whether a line above added the two on 32 bits, and a test found the sum no less than a term.
fn has_no_carry(w: &Walk, x: Reg, y: Reg) -> bool
    requires {
        WalkOk w.now × Live (out_of w.now) (Operand.Reg x) × Live (out_of w.now) (Operand.Reg y)
    }
    ensures { T result → NoCarry w.now (Operand.Reg x) (Operand.Reg y) }
{
    let (first, second) = if x.id <= y.id { (x, y) } else { (y, x) };
    let expr = Expr::Bin {
        op: BinOp::Add,
        s: Size::S32,
        lhs: reg(first),
        rhs: reg(second),
    };
    let Some(sum) = w
        .t
        .table
        .find(&w.analyses.dom, &Key::Pure { expr }, w.block)
    else {
        return false;
    };
    let (x, y) = (reg(x), reg(y));
    if !is_made(w.out, &w.t.values, sum, BinOp::Add, Size::S32, x, y) {
        return false;
    }
    if is_no_less(w, sum, x) {
        return true;
    }
    is_no_less(w, sum, y)
}

fn narrow(w: &Walk, op: BinOp, a: Operand, b: Operand) -> Option<Narrow>
    requires { WalkOk w.now × Live (out_of w.now) a × Live (out_of w.now) b }
    ensures { IfSome result (AsNarrow w.now op a b) }
{
    if !w.t.values.known_of(a).fits(Width::W32) || !w.t.values.known_of(b).fits(Width::W32) {
        return None;
    }
    let lhs = unextended(w.out, &w.t.values, Width::W32, a);
    let rhs = unextended(w.out, &w.t.values, Width::W32, b);
    let Operand::Reg { reg: x } = lhs else {
        return None;
    };
    let Operand::Reg { reg: y } = rhs else {
        return None;
    };
    match op {
        BinOp::Add if has_no_carry(w, x, y) => Some(Narrow { op, lhs, rhs }),
        BinOp::Sub if is_no_less(w, lhs, rhs) => Some(Narrow { op, lhs, rhs }),
        _ => None,
    }
}

/// It waits for the last walk, since orders are read from the whole words.
pub fn rule(w: &mut Walk, dest: Dest, op: BinOp, s: Size, a: Operand, b: Operand) -> Option<Operand>
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × Live (out_of w.old) b
    }
    ensures { LimbRule w.old w.new dest s op a b result }
{
    let Size::S64 = s else {
        return None;
    };
    if w.stage == Stage::Early {
        return None;
    }
    let n = narrow(w, op, a, b)?;
    Some(n.emit(w, dest))
}
