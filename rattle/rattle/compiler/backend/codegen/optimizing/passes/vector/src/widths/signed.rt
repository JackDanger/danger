// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The widths in which a signed number fits.

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use BinOp, Cond as CondOf };
ghost { from Rattle.vector.specs.Turns.Bounds use Filled, Shapely };
ghost { from Rattle.vector.specs.View use Found };
ghost { from Rattle.vector.specs.Widths use Extends, ExtendsIf, Offsets, is_signed };
ghost { from RattleLemmas.Widths use bits };

use crate::bounds::Bounds;
use crate::groups::{is_wider, vector};
use crate::turn::Turn;
use crate::widths::{fit, is_signed, narrower, wider};
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, LaneSet, Operand, VectorOp};
use mid_func::lanes;
use mid_func::operand::reg;
use support::word;

/// The narrowest lanes that hold the number with a sign bit of 0.
fn fit_signed(most: u64) -> Width
    ensures { (most ≤ 2 ^ (bits (width result) - 1) - 1) ⊎ (bits (width result) ≡ 64) }
{
    if most <= u64::MAX / 2 {
        fit(2 * most)
    } else {
        Width::W64
    }
}

/// The narrowest lanes whose signed number, extended to `w` bits, is the operand's low `w` bits, by
/// the operand's bound and by the row that writes it.
fn signed_at(f: &Func, t: &Turn, b: &Bounds, w: Width, a: Operand) -> Width
    requires { Found f.now t.now × Shapely b.now × Filled b.now f.now t.now }
    ensures { Extends f.now t.now b.now w a result }
{
    let mut found = fit_signed(b.of(f, t, a));
    match t.origin(f, a) {
        Operand::Imm { bits } => found = narrower(found, fit_signed(taken_by(w, bits))),
        Operand::Reg { reg } => {
            if let Some(row) = t.writer(f, reg) {
                if let Inst::Sext { from, to, .. } = t.row(f, row) {
                    if !is_wider(w, word::width_of(to)) {
                        found = narrower(found, from);
                    }
                }
            }
        }
    }
    narrower(found, w)
}

fn is_ring(op: BinOp) -> bool
    ensures { result ≡ true → (op ≡ BinOp.Add) ⊎ (op ≡ BinOp.Sub) ⊎ (op ≡ BinOp.Mul) }
{
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul => true,
        _ => false,
    }
}

/// The lanes that hold a sum, difference or product in that way: twice those of its operands.
fn signed_sum(f: &Func, t: &Turn, b: &Bounds, w: Width, a: Operand) -> Option<Width>
    requires { Found f.now t.now × Shapely b.now × Filled b.now f.now t.now }
    ensures { ExtendsIf f.now t.now b.now w a result }
{
    let Operand::Reg { reg } = t.origin(f, a) else {
        return None;
    };
    let row = t.writer(f, reg)?;
    let Inst::Bin {
        op,
        s,
        lhs,
        rhs,
        ..
    } = t.row(f, row)
    else {
        return None;
    };
    if !is_ring(op) {
        return None;
    }
    if is_wider(w, word::width_of(s)) {
        return None;
    }
    let both = wider(signed_at(f, t, b, w, lhs), signed_at(f, t, b, w, rhs));
    if is_wider(w, both) {
        Some(lanes::twice(both))
    } else {
        None
    }
}

fn signed_in(f: &Func, t: &Turn, b: &Bounds, w: Width, a: Operand) -> Width
    requires { Found f.now t.now × Shapely b.now × Filled b.now f.now t.now }
    ensures { Extends f.now t.now b.now w a result }
{
    let found = signed_at(f, t, b, w, a);
    match signed_sum(f, t, b, w, a) {
        Some(other) => narrower(found, other),
        None => found,
    }
}

/// The narrowest lanes that hold both operands in that way.
pub fn signed_fit(f: &Func, t: &Turn, b: &Bounds, w: Width, lhs: Operand, rhs: Operand) -> Width
    requires { Found f.now t.now × Shapely b.now × Filled b.now f.now t.now }
    ensures { Extends f.now t.now b.now w lhs result × Extends f.now t.now b.now w rhs result }
{
    wider(signed_in(f, t, b, w, lhs), signed_in(f, t, b, w, rhs))
}

/// The lanes of a shift by `count` to the right with the sign: `holds`, which have the operand with
/// its sign, if they can shift so far, and else those of the size.
pub fn sar_width(set: &LaneSet, whole: Width, holds: Width, count: u64) -> Width {
    if count < word::bits(holds) as u64 && lanes::has(set, vector(VectorOp::Sar), holds) {
        holds
    } else {
        whole
    }
}

/// What adding `n` takes from a number of `w` bits.
fn taken_by(w: Width, n: u64) -> u64
    ensures { (n < 2 ^ 64) × (result ≡ (2 ^ 64 - n) % 2 ^ 64 % 2 ^ bits (width w)) }
{
    word::low(w, word::neg(n))
}

/// The narrower lanes in which an unsigned test of `x - a` against a number has its outcome: they
/// hold `x` and the number plus `a`, so a difference that wraps is above the number in them too.
pub fn of_difference(
    f: &Func,
    t: &Turn,
    b: &Bounds,
    cond: Cond,
    w: Width,
    lhs: Operand,
    rhs: Operand,
) -> Option<Width>
    requires { Found f.now t.now × Shapely b.now × Filled b.now f.now t.now }
    ensures { (at : Width) → result ≡ Option.some at → Offsets f.now t.now b.now cond w lhs rhs at }
{
    let Operand::Reg { reg: r } = lhs else {
        return None;
    };
    let Operand::Imm { bits: against } = rhs else {
        return None;
    };
    let Inst::Bin {
        op: BinOp::Add,
        s,
        lhs: x,
        rhs: Operand::Imm { bits },
        ..
    } = t.row(f, t.writer(f, r)?)
    else {
        return None;
    };
    let a = taken_by(w, bits);
    let number = word::low(w, against);
    if is_signed(cond) || word::width_of(s) != w || a > 0xffff || number > 0xffff {
        return None;
    }
    let at = fit(b.of(f, t, x) | (a + number));
    if is_wider(w, at) { Some(at) } else { None }
}

/// Whether the test has its outcome in lanes that hold both sides with their signs.
pub fn keeps_sign(cond: Cond) -> bool
    ensures { result ≡ true → (is_signed cond ≡ true) ⊎ (cond ≡ CondOf.Eq) ⊎ (cond ≡ CondOf.Ne) }
{
    match cond {
        Cond::Eq | Cond::Ne => true,
        _ => is_signed(cond),
    }
}
