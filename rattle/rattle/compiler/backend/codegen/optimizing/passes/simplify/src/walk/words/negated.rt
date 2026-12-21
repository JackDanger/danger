// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `0 - x` is a negation. A product by -1 is one, two of them cancel, adding one is a subtraction,
//! and a negated top bit is a shift with the sign. A float that is a constant is negated here.

ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.mid.types use BinOp, Operand };
ghost { from Rattle.simplify.specs.Walk.Reading use NegatedIs, Negates, Signs, TopBit, top_place };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Both as Both_, Holding, Live, Readable as Readable_, Valued, WalkOk, out_of, word_of
};
ghost { from Rattle.walk_rules.specs.Lemmas.Arith use P };
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use On };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::arith;
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::value_table::{Expr, Key};
use crate::walk::tables::values::{Values, def, resolved};
use crate::walk::words::signed;
use machine::{Float, Size, Width};
use mid::{BinOp, Func, Inst, Operand, Reg};
use mid_func::operand::{imm, reg, same};
use support::word;

/// The `x` of an operand that is `0 - x` at 64 bits.
fn taken(out: &Func, v: &Values, a: Operand) -> Option<Operand>
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { Negates out.now v.now a result }
{
    let Inst::Bin {
        op,
        s,
        lhs,
        rhs,
        ..
    } = def(out, v, a)
    else {
        return None;
    };
    let BinOp::Sub = op else {
        return None;
    };
    let Size::S64 = s else {
        return None;
    };
    if same(resolved(out, v, lhs), imm(0)) {
        Some(rhs)
    } else {
        None
    }
}

/// Whether the product, or the shift with which the last walk starts it, is at hand.
fn is_at_hand(w: &Walk, x: Operand, n: u64) -> bool
    requires { WalkOk w.now }
{
    let odd = n >> u64::trailing_zeros(n).min(63);
    let (op, by) = if w.stage == Stage::Early {
        (BinOp::Mul, n)
    } else {
        (
            BinOp::Shl,
            u64::trailing_zeros(odd.saturating_sub(1)) as u64,
        )
    };
    let (s, lhs, rhs) = (Size::S64, x, imm(by));
    let expr = Expr::Bin { op, s, lhs, rhs };
    w.t.table
        .find(&w.analyses.dom, &Key::Pure { expr }, w.block)
        .is_some()
}

/// `(x + m) * n` is `x * n + m * n`, where an address can take the number.
fn of_sum(w: &mut Walk, dest: Dest, a: Operand, n: u64) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × (n < P Size.S64) }
    ensures {
        Valued w.old w.new dest
          (Holding a)
          (word_of (On Size.S64 BinOp.Mul a (Operand.Imm n)))
          result
    }
{
    if let Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        lhs,
        rhs: Operand::Imm { bits },
        ..
    } = def(w.out, &w.t.values, a)
    {
        if is_at_hand(w, lhs, n) {
            let part = arith::product(w, Dest::Fresh, Size::S64, lhs, n);
            return arith::added(w, dest, Size::S64, part, word::mul(bits, n));
        }
    }
    arith::product(w, dest, Size::S64, a, n)
}

pub fn product(w: &mut Walk, dest: Dest, s: Size, a: Operand, n: u64) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × (n < P s) }
    ensures {
        Valued w.old w.new dest (Holding a) (word_of (On s BinOp.Mul a (Operand.Imm n))) result
    }
{
    if signed::stays_whole(w, s, a, n) {
        return arith::plain(w, dest, BinOp::Mul, s, a, imm(n));
    }
    let Size::S64 = s else {
        return arith::product(w, dest, s, a, n);
    };
    if n != u64::MAX {
        if is_sign(w.out, &w.t.values, a) {
            return times(w, dest, a, imm(n));
        }
        return of_sum(w, dest, a, n);
    }
    match taken(w.out, &w.t.values, a) {
        Some(x) => arith::zext(w, dest, Width::W64, x),
        None => arith::plain(w, dest, BinOp::Sub, Size::S64, imm(0), a),
    }
}

pub fn sum(w: &mut Walk, dest: Dest, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × Live (out_of w.old) b
    }
    ensures { Valued w.old w.new dest (Both_ a b) (word_of (On Size.S64 BinOp.Add a b)) result }
{
    if let Some(x) = taken(w.out, &w.t.values, b) {
        return signed::difference(w, dest, a, x);
    }
    if let Some(x) = taken(w.out, &w.t.values, a) {
        return signed::difference(w, dest, b, x);
    }
    signed::sum(w, dest, a, b)
}

/// Whether the operand is the sign of a word in every bit, so 0 or -1.
fn is_sign(out: &Func, v: &Values, a: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { T result → Signs out.now v.now a }
{
    let Inst::Bin { op, s, rhs, .. } = def(out, v, a) else {
        return false;
    };
    let BinOp::Sar = op else {
        return false;
    };
    let Size::S64 = s else {
        return false;
    };
    same(rhs, imm(63))
}

/// A product by 0 or -1, as in the high word of a product of 128 bits, is a mask and a negation.
pub fn times(w: &mut Walk, dest: Dest, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × Live (out_of w.old) b
    }
    ensures { Valued w.old w.new dest (Both_ a b) (word_of (On Size.S64 BinOp.Mul a b)) result }
{
    if is_sign(w.out, &w.t.values, a) || is_sign(w.out, &w.t.values, b) {
        let kept = arith::plain(w, Dest::Fresh, BinOp::And, Size::S64, a, b);
        return arith::plain(w, dest, BinOp::Sub, Size::S64, imm(0), kept);
    }
    arith::plain(w, dest, BinOp::Mul, Size::S64, a, b)
}

fn top_place(s: Size) -> u64
    ensures { result ≡ top_place s }
{
    match s {
        Size::S32 => 31,
        Size::S64 => 63,
    }
}

/// The `x` of an operand that is the top bit of `x`, brought down by a shift.
pub fn top_of(out: &Func, v: &Values, s: Size, a: Operand) -> Option<Operand>
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { TopBit out.now v.now s a result }
{
    match def(out, v, a) {
        Inst::Bin {
            op: BinOp::Shr,
            s: size,
            lhs,
            rhs,
            ..
        } if size == s && same(rhs, imm(top_place(s))) => Some(lhs),
        _ => None,
    }
}

/// Writes `0 - (x >> top bit)` as one shift with the sign, and else goes on to `with_register`. It
/// waits for the last walk, since not every machine has this shift on lanes.
pub fn of_top_bit(w: &mut Walk, dest: Dest, op: BinOp, s: Size, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) a
        × Live (out_of w.old) b
        × ((n : ℕ) → a ≡ Operand.Imm n → n < P s)
    }
    ensures { Valued w.old w.new dest (Both_ a b) (word_of (On s op a b)) result }
{
    if op == BinOp::Sub && same(a, imm(0)) && w.stage == Stage::Last {
        if let Some(x) = top_of(w.out, &w.t.values, s, b) {
            return arith::plain(w, dest, BinOp::Sar, s, x, imm(top_place(s)));
        }
    }
    arith::limbs::with_register(w, dest, op, s, a, b)
}

/// The bits of the float with its sign turned, if it is a constant.
pub fn constant(v: &Values, f: Float, src: Reg) -> Option<u64>
    requires { src.id < REGS }
    ensures { NegatedIs v.now f src result }
{
    let known = v.known_of(reg(src));
    if !known.is_exact() {
        return None;
    }
    match f {
        Float::F32 => Some(known.lo ^ 1 << 31),
        Float::F64 => Some(known.lo ^ 1 << 63),
    }
}
