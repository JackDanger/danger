// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Quotients and remainders of lanes by a number. `simplify` turns each quotient line into
//! products.

ghost { from Rattle.lower_wordwise.specs.Lemmas.Dividing use signed_lane };
ghost { from Rattle.machine.specs.Sizes use size, width };
ghost { from Rattle.mid.specs.Ops use bin, div };
ghost { from Rattle.mid.types use BinOp, Operand };
ghost { from Rattle.vector.specs.Lanes.Divided use Divides, Holds, Negated, Signed as SignedBy };
ghost {
  from Rattle.vector.specs.Groups use AtMost, Held, Ready as IsReady, Shaped, Wrote, group_of
};
ghost { from Rattle.vector.specs.Turns.Moment use Pure, Set, Stays, turns, value_of };
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from RattleLemmas.Widths use bits };
ghost { from RattleLemmas.Words use truncate as cut };
ghost { from std.Option use some };

use crate::body::Body;
use crate::groups::{Emitter, Group, each, is_wider, vector};
use crate::widths::signed;
use machine::{Size, Width};
use mid::{BinOp, DivOp, LaneSet, Operand, VectorOp};
use mid_func::lanes;
use mid_func::operand::imm;
use support::word;

/// Whether lanes of this width are no wider than 16 bits.
fn is_short(w: Width) -> bool
    ensures { result ≡ true → bits (width w) ≤ 16 }
{
    !is_wider(w, Width::W16)
}

/// Whether the operand is a number that lanes of 16 bits hold with its sign.
fn is_small(s: Size, rhs: Operand) -> bool
    ensures { result ≡ true → (n : ℕ) → rhs ≡ Operand.Imm n → cut (size s) n ≤ 32767 }
{
    match rhs {
        Operand::Imm { bits } => word::low(word::width_of(s), bits) <= 0x7fff,
        Operand::Reg { .. } => false,
    }
}

/// The lanes in which a number is divided. It is at most `most`, lanes of `holds` have it with its
/// sign, and `need` says how much of the result is read.
pub fn width_for(op: DivOp, s: Size, most: u64, holds: Width, need: Width, rhs: Operand) -> Width
    ensures { Holds op s most holds rhs result }
{
    match op {
        DivOp::Div | DivOp::Rem if most <= 0xffff => Width::W16,
        DivOp::Div | DivOp::Rem if most <= 0xffff_ffff => Width::W32,
        DivOp::SignedDiv | DivOp::SignedRem
            if is_short(holds) && is_short(need) && is_small(s, rhs) => { Width::W16 }
        _ => word::width_of(s),
    }
}

/// Whether `simplify` can turn a quotient of these lanes into products. At 32 bits it needs
/// `MulWide`.
fn has_products(set: &LaneSet, w: Width) -> bool {
    match w {
        Width::W16 => lanes::has(set, each(BinOp::MulHigh), w),
        Width::W32 => lanes::has(set, vector(VectorOp::MulWide), w),
        Width::W8 | Width::W64 => false,
    }
}

/// Whether lanes of this width may be divided by `d`.
fn can_divide(set: &LaneSet, w: Width, d: u64) -> bool
    ensures { result ≡ true → (0 < d) × (d < 2 ^ bits (width w)) }
{
    has_products(set, w) && 0 < d && d <= word::mask(w)
}

/// The quotients of unsigned lanes that are at most `most`. In lanes of 16 bits that may take one
/// product: the upper half of a product with a little more than the reciprocal, whose excess stays
/// below one. Otherwise `simplify` takes the line, and it knows the width alone.
fn quotients(e: &mut Emitter, a: Group, most: u64, d: u64) -> Group
    requires { IsReady e.old × Held e.old a }
    ensures {
        Shaped e.new result a.w
        × Wrote e.old e.new (λ φ ρ ρ'. (f : ℕ → ℕ)
            → AtMost e.old.turns f most
            → Carries e.old.turns ρ (group_of a) f
            → Carries e.old.turns ρ' (group_of result) (λ j. cut (width a.w) (f j) / d))
    }
{
    if a.w == Width::W16 && most <= 0xffff && 1 < d && d <= 0xffff {
        for shift in 0..16 {
            let scale = 1u64 << (16 + shift);
            let by = scale / d + 1;
            if by <= 0xffff && most * (by * d - scale) < scale {
                let upper = e.with(each(BinOp::MulHigh), a, by);
                return e.shift(VectorOp::Shr, upper, shift);
            }
        }
    }
    e.need(can_divide(e.set, a.w, d));
    e.with(vector(VectorOp::Quotient), a, d)
}

/// Each lane, or its negative where the mask is set.
fn negated_by(e: &mut Emitter, mask: Group, a: Group) -> Group
    requires { IsReady e.old × Held e.old a × Shaped e.old mask a.w }
    ensures {
        Shaped e.new result a.w
        × Wrote e.old e.new
            (λ φ ρ ρ'. Negated e.old.turns ρ ρ' (group_of result) (group_of mask) (group_of a) a.w)
    }
{
    let flipped = e.wordwise(each(BinOp::Xor), a, mask);
    e.wordwise(each(BinOp::Sub), flipped, mask)
}

/// The quotients of signed lanes by a positive number, by their magnitudes.
fn signed_quotients(e: &mut Emitter, a: Group, d: u64) -> Group
    requires { IsReady e.old × Held e.old a }
    ensures {
        Shaped e.new result a.w
        × Wrote e.old e.new (λ φ ρ ρ'. (f : ℕ → ℕ)
            → Carries e.old.turns ρ (group_of a) f
            → Carries e.old.turns ρ'
                (group_of result)
                (λ j. signed_lane (width a.w) (cut (width a.w) (f j)) d))
        × (e.new.ok ≡ true → SignedBy a.w d)
    }
{
    e.need(d <= word::mask(a.w) / 2);
    let signs = e.shift(VectorOp::Sar, a, word::bits(a.w) as u64 - 1);
    let magnitudes = negated_by(e, signs, a);
    let whole = quotients(e, magnitudes, u64::MAX, d);
    negated_by(e, signs, whole)
}

/// What is left of `a` past `quotient` times `d`.
fn remainders(e: &mut Emitter, a: Group, quotient: Group, d: u64) -> Group
    requires { IsReady e.old × Held e.old a × Shaped e.old quotient a.w }
    ensures {
        Shaped e.new result a.w
        × Wrote e.old e.new (λ φ ρ ρ'. (f g : ℕ → ℕ)
            → Carries e.old.turns ρ (group_of a) f
            → Carries e.old.turns ρ (group_of quotient) g
            → Carries e.old.turns ρ' (group_of result) (λ j.
              bin BinOp.Sub (width a.w) (cut (width a.w) (f j)) (cut (width a.w) (g j * d))))
    }
{
    let by = e.splat(imm(d), a.w);
    let whole = e.product(quotient, by, u64::MAX);
    e.wordwise(each(BinOp::Sub), a, whole)
}

/// Each lane of `a`, divided by `d` as the operation says.
fn divided(e: &mut Emitter, op: DivOp, a: Group, most: u64, d: u64) -> Group
    requires { IsReady e.old × Held e.old a }
    ensures { Shaped e.new result a.w × Divides e.old e.new op a most result d }
{
    match op {
        DivOp::Div => quotients(e, a, most, d),
        DivOp::SignedDiv => signed_quotients(e, a, d),
        DivOp::Rem => {
            let whole = quotients(e, a, most, d);
            remainders(e, a, whole, d)
        }
        DivOp::SignedRem => {
            let whole = signed_quotients(e, a, d);
            remainders(e, a, whole, d)
        }
    }
}

/// The row's division, which works in lanes if it is by a number.
pub fn divide(b: &mut Body, op: DivOp, s: Size, lhs: Operand, rhs: Operand, need: Width) -> Group
    requires { Set b.old }
    ensures {
        Held b.new.e result
        × Pure b.old b.new (λ σ μ ρ ρ'.
          Stays σ μ ρ lhs
          → (v : ℕ → ℕ)
          → ((j : ℕ)
              → j < turns σ
              → div op
                  (size s)
                  (cut (size s) (value_of σ μ lhs j))
                  (cut (size s) (value_of σ μ rhs j))
                ≡ some (v j))
          → Carries (turns σ) ρ' (group_of result) v)
    }
{
    let most = b.most(lhs);
    let holds = signed::signed_fit(b.f, b.t, &b.p.bounds, word::width_of(s), lhs, lhs);
    let a = b.value(lhs, width_for(op, s, most, holds, need, rhs));
    let Operand::Imm { bits } = rhs else {
        b.e.need(false);
        return a;
    };
    divided(&mut b.e, op, a, most, word::low(word::width_of(s), bits))
}
