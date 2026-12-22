// Modified by Anthropic, 2026-12-14

//! An operation on two floats. A quotient by a power of two is the product with its inverse, which
//! rounds the same number. An operation on known floats and a known whole number made a float
//! become constants.

ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.mid.types use Inst, Operand, Reg-Type as Reg };
ghost { from Rattle.simplify.specs.Walk.Between use Computed };
ghost { from Rattle.simplify.specs.Walk.Folding use FoldedIs };
ghost { from Rattle.simplify.specs.Walk.Reading use Inverse, InverseIs, Whole, WholeIs };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };

use crate::values::floats;
use crate::walk::lanes::floats::singles;
use crate::walk::lanes::moved;
use crate::walk::state::{Dest, Walk};
use crate::walk::tables::value_table::{Expr, OnFloats};
use crate::walk::tables::values::Values;
use crate::walk::{format_known, lanes};
use machine::Float;
use mid::{FloatOp, Operand, Reg};
use mid_func::operand::{imm, reg};

/// The bits of 1 / x, if x is a positive power of two and neither is subnormal.
fn inverse_bits(f: Float, bits: u64) -> Option<u64>
    ensures { Inverse f bits result }
{
    // `unit` is the lowest bit of the exponent's field, and the fields of x and 1 / x add up to
    // `both`.
    let (unit, both) = match f {
        Float::F32 => (1 << 23, 254),
        Float::F64 => (1 << 52, 2046),
    };
    let field = bits / unit;
    if bits % unit == 0 && 0 < field && field < both {
        Some((both - field) * unit)
    } else {
        None
    }
}

fn inverse(v: &Values, of: OnFloats) -> Option<u64>
    requires { of.rhs.id < REGS }
    ensures { InverseIs v.now of result }
{
    let FloatOp::Div = of.op else {
        return None;
    };
    let known = v.known_of(reg(of.rhs));
    if !known.is_exact() {
        return None;
    }
    inverse_bits(of.f, known.lo)
}

/// The bits of the float that the word `n` makes, at 32 or at 64 bits, if `n` is below 2 ^ 24. Both
/// sizes read such a word as the same number, not negative, and both formats hold it exactly.
fn whole_bits(f: Float, n: u64) -> Option<u64>
    ensures { Whole f n result }
{
    if n >= 1 << 24 {
        return None;
    }
    if n == 0 {
        return Some(0);
    }
    // The leading digit of `n` lands on the exponent's field, and adds one to it.
    let top = 63 - u64::leading_zeros(n) as u64;
    match f {
        Float::F32 => Some(((126 + top) << 23) + (n << (23 - top))),
        Float::F64 => Some(((1022 + top) << 52) + (n << (52 - top))),
    }
}

/// The bits of the float that `src` makes, if it holds a known number that `whole_bits` takes.
pub fn whole(v: &Values, f: Float, src: Reg) -> Option<u64>
    requires { src.id < REGS }
    ensures { WholeIs v.now f src result }
{
    let known = v.known_of(reg(src));
    if !known.is_exact() {
        return None;
    }
    whole_bits(f, known.lo)
}

/// The result, if both operands are known.
fn of_numbers(v: &Values, of: OnFloats) -> Option<u64>
    requires { (of.lhs.id < REGS) × (of.rhs.id < REGS) }
    ensures { FoldedIs v.now of result }
{
    let a = v.known_of(reg(of.lhs));
    if !a.is_exact() {
        return None;
    }
    let b = v.known_of(reg(of.rhs));
    if !b.is_exact() {
        return None;
    }
    floats::fold(of.op, of.f, a.lo, b.lo)
}

fn numbered(w: &mut Walk, dst: Reg, of: OnFloats) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) (Operand.Reg of.lhs)
        × Live (out_of w.old) (Operand.Reg of.rhs)
    }
    ensures {
        WalkOk w.new
        × ((d : Reg) → Computed w.old w.new dst (Inst.FloatBin of.op of.f d of.lhs of.rhs) result)
    }
{
    let dest = Dest::Reg { reg: dst };
    match singles::as_line(w, of) {
        Some(line) => lanes::numbered(w, dest, line),
        None if singles::is_masked(w, of) => singles::masked(w, dest, of),
        None => w.value(dest, Expr::Float { of }, format_known(of.f)),
    }
}

pub fn value(w: &mut Walk, dst: Reg, of: OnFloats) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) (Operand.Reg of.lhs)
        × Live (out_of w.old) (Operand.Reg of.rhs)
    }
    ensures {
        WalkOk w.new
        × ((d : Reg) → Computed w.old w.new dst (Inst.FloatBin of.op of.f d of.lhs of.rhs) result)
    }
{
    if let Some(bits) = of_numbers(&w.t.values, of) {
        return reg(moved(w, Dest::Reg { reg: dst }, imm(bits)));
    }
    let Some(bits) = inverse(&w.t.values, of) else {
        return numbered(w, dst, of);
    };
    let product = OnFloats {
        op: FloatOp::Mul,
        rhs: moved(w, Dest::Fresh, imm(bits)),
        ..of
    };
    numbered(w, dst, product)
}
