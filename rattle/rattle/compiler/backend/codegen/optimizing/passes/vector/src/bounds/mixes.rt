// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A sum of two products whose weights add up to 255, as a blend of two colors is.

ghost { from Rattle.vector.specs.Turns.Bounds use FilledTo, RowMost, Shapely };
ghost { from Rattle.vector.specs.Lanes.Distance use Mixed, Product, Rest, SumAtMost };
ghost { from Rattle.vector.specs.View use InTable, len_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::bounds::Bounds;
use crate::bounds::distance::Two;
use crate::turn::Turn;
use mid::{BinOp, Func, Inst, Operand};
use mid_func::operand::{imm, same};

fn product(f: &Func, t: &Turn, a: Operand) -> Option<Two>
    requires { InTable f.now t.now }
    ensures { IfSome result (Product f.now t.now a) }
{
    let Operand::Reg { reg } = t.origin(f, a) else {
        return None;
    };
    let Some(row) = t.writer(f, reg) else {
        return None;
    };
    let Inst::Bin {
        op: BinOp::Mul,
        lhs,
        rhs,
        ..
    } = t.row(f, row)
    else {
        return None;
    };
    Some(Two { x: lhs, y: rhs })
}

/// Whether `a` is what the byte `of` lacks of 255.
fn is_rest(f: &Func, t: &Turn, a: Operand, of: Operand) -> bool
    requires { InTable f.now t.now }
    ensures { T result → Rest f.now t.now a of }
{
    let Operand::Reg { reg } = t.origin(f, a) else {
        return false;
    };
    let Some(row) = t.writer(f, reg) else {
        return false;
    };
    let Inst::Bin {
        op: BinOp::Xor,
        lhs,
        rhs,
        ..
    } = t.row(f, row)
    else {
        return false;
    };
    same(lhs, of) && same(rhs, imm(255))
}

/// The most of the two products, if their second factors are such weights.
fn weighed(b: &Bounds, f: &Func, t: &Turn, row: usize, p: Two, q: Two) -> Option<u64>
    requires { Shapely b.now × InTable f.now t.now × FilledTo b.now f.now t.now row }
    ensures { IfSome result (Mixed f.now t.now b.now p q) }
{
    let (x, y) = (b.of_before(f, t, row, p.x), b.of_before(f, t, row, q.x));
    let weight = b.of_before(f, t, row, p.y);
    if x > 0xffff || y > 0xffff || weight > 255 {
        return None;
    }
    if !is_rest(f, t, q.y, p.y) {
        return None;
    }
    Some(255 * if x < y { y } else { x })
}

fn turned(two: Two) -> Two
    ensures { (result.x ≡ two.y) × (result.y ≡ two.x) }
{
    Two { x: two.y, y: two.x }
}

fn in_any_order(b: &Bounds, f: &Func, t: &Turn, row: usize, p: Two, q: Two) -> Option<u64>
    requires { Shapely b.now × InTable f.now t.now × FilledTo b.now f.now t.now row }
    ensures { IfSome result (Mixed f.now t.now b.now p q) }
{
    if let Some(first) = weighed(b, f, t, row, p, q) {
        return Some(first);
    }
    if let Some(second) = weighed(b, f, t, row, turned(p), q) {
        return Some(second);
    }
    if let Some(third) = weighed(b, f, t, row, p, turned(q)) {
        return Some(third);
    }
    let Some(last) = weighed(b, f, t, row, turned(p), turned(q)) else {
        return None;
    };
    Some(last)
}

fn of_sides(b: &Bounds, f: &Func, t: &Turn, row: usize, lhs: Operand, rhs: Operand) -> Option<u64>
    requires { Shapely b.now × InTable f.now t.now × FilledTo b.now f.now t.now row }
    ensures { IfSome result (SumAtMost f.now t.now b.now lhs rhs) }
{
    let Some(p) = product(f, t, lhs) else {
        return None;
    };
    let Some(q) = product(f, t, rhs) else {
        return None;
    };
    if let Some(first) = in_any_order(b, f, t, row, p, q) {
        return Some(first);
    }
    let Some(last) = in_any_order(b, f, t, row, q, p) else {
        return None;
    };
    Some(last)
}

/// The most of the row, if it is such a sum.
pub fn most(b: &Bounds, f: &Func, t: &Turn, row: usize) -> Option<u64>
    requires {
        Shapely b.now
        × InTable f.now t.now
        × FilledTo b.now f.now t.now row
        × (row < len_of f.now t.now)
    }
    ensures { IfSome result (RowMost b.now f.now t.now row) }
{
    let Inst::Bin {
        op: BinOp::Add,
        lhs,
        rhs,
        ..
    } = t.row(f, row)
    else {
        return None;
    };
    let Some(found) = of_sides(b, f, t, row, lhs, rhs) else {
        return None;
    };
    Some(found)
}
