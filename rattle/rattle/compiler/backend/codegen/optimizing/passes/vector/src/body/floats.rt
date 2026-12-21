// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operations on lanes of floats.

ghost { from Rattle.lanes_theory.specs.Lane use result as lane_result };
ghost { from Rattle.machine.specs.Sizes use format, size, width };
ghost { from Rattle.machine.types use Float, Size, Width };
ghost { from Rattle.mid.specs.Floats use arith as floating, fused as fused_product };
ghost { from Rattle.mid.specs.Lanes use format_of };
ghost { from Rattle.mid.types use Operand };
ghost { from Rattle.vector.specs.Groups use Held as Owned, Shaped, group_of };
ghost { from Rattle.vector.specs.Turns.Moment use Pure, Set, Stays, turns, value_of };
ghost { from Rattle.vector.specs.View use line_taken };
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from Rattle.vector_theory.specs.Lemmas.Carrying.Rows use Precise };
ghost { from RattleLemmas.Floats use from_int };
ghost { from RattleLemmas.Widths use sign_place as hbits };
ghost { from RattleLemmas.Words use truncate as cut };

use crate::body::Body;
use crate::groups::{Group, each, vector};
use crate::rows::casts;
use crate::widths;
use machine::{Float, Size, Width};
use mid::{BinOp, FloatOp, LaneOp, Operand, Reg, VectorOp};
use mid_func::operand::reg;
use support::word;

/// Whether `IntToFloat` on lanes of 32 bits gives the float: an `f32` of a number that fits them.
fn converts(f: Float, s: Size, most: u64) -> bool
    ensures { result ≡ true → (f ≡ Float.F32) × ((s ≡ Size.S32) ⊎ (most ≤ 2147483647)) }
{
    f == Float::F32 && (s == Size::S32 || most <= 0x7fff_ffff)
}

pub fn to_float(body: &mut Body, f: Float, s: Size, src: Reg) -> Group
    requires { Set body.old }
    ensures {
        Owned body.new.e result
        × Pure body.old body.new (λ σ μ ρ ρ'.
          Stays σ μ ρ (Operand.Reg src)
          → Carries
              (turns σ)
              ρ'
              (group_of result)
              (λ j. from_int (format f) (size s) (cut (size s) (value_of σ μ (Operand.Reg src) j))))
    }
{
    if let Float::F64 = f {
        return casts::to_double(body, s, src);
    }
    let most = body.most(reg(src));
    body.e.need(converts(f, s, most));
    let a = body.value(reg(src), Width::W32);
    body.e.wordwise(vector(VectorOp::IntToFloat), a, a)
}

pub fn float(body: &mut Body, op: FloatOp, f: Float, lhs: Reg, rhs: Reg) -> Group
    requires { Set body.old }
    ensures {
        Owned body.new.e result
        × Precise f result.w
        × Pure body.old body.new (λ σ μ ρ ρ'.
          Stays σ μ ρ (Operand.Reg lhs)
          → Stays σ μ ρ (Operand.Reg rhs)
          → Carries (turns σ) ρ' (group_of result) (λ j.
            floating μ.m₀.space.floats op
              (format_of (width result.w))
              (cut (width result.w) (value_of σ μ (Operand.Reg lhs) j))
              (cut (width result.w) (value_of σ μ (Operand.Reg rhs) j))))
    }
{
    let a = body.value(reg(lhs), widths::of_float(f));
    let b = body.value(reg(rhs), widths::of_float(f));
    body.e.wordwise(LaneOp::Float { op }, a, b)
}

/// A line that `takes_line` admits.
pub fn single(body: &mut Body, op: LaneOp, lhs: Operand, rhs: Operand) -> Group
    requires { Set body.old }
    ensures {
        Shaped body.new.e result Width.W32
        × Pure body.old body.new (λ σ μ ρ ρ'.
          Stays σ μ ρ lhs
          → Stays σ μ ρ rhs
          → line_taken op Width.W32 ≡ true
          → Carries (turns σ) ρ' (group_of result) (λ j.
            lane_result μ.m₀.space.floats op Width.W32 (value_of σ μ lhs j) (value_of σ μ rhs j)))
    }
{
    let a = body.value(lhs, Width::W32);
    let b = body.value(rhs, Width::W32);
    body.e.wordwise(op, a, b)
}

/// `a * b + c`, with one rounding.
pub fn fused(body: &mut Body, f: Float, a: Reg, b: Reg, c: Reg) -> Group
    requires { Set body.old }
    ensures {
        Owned body.new.e result
        × Precise f result.w
        × Pure body.old body.new (λ σ μ ρ ρ'.
          Stays σ μ ρ (Operand.Reg a)
          → Stays σ μ ρ (Operand.Reg b)
          → Stays σ μ ρ (Operand.Reg c)
          → Carries (turns σ) ρ' (group_of result) (λ j.
            fused_product μ.m₀.space.floats
              (format f)
              (cut (width result.w) (value_of σ μ (Operand.Reg a) j))
              (cut (width result.w) (value_of σ μ (Operand.Reg b) j))
              (cut (width result.w) (value_of σ μ (Operand.Reg c) j))))
    }
{
    let w = widths::of_float(f);
    let x = body.value(reg(a), w);
    let y = body.value(reg(b), w);
    let z = body.value(reg(c), w);
    body.e.fused(f, x, y, z)
}

pub fn negated(body: &mut Body, f: Float, src: Reg) -> Group
    requires { Set body.old }
    ensures {
        Owned body.new.e result
        × Precise f result.w
        × Pure body.old body.new (λ σ μ ρ ρ'.
          Stays σ μ ρ (Operand.Reg src)
          → Carries (turns σ) ρ' (group_of result) (λ j.
            bit_xor
              (cut (width result.w) (value_of σ μ (Operand.Reg src) j))
              (2 ^ hbits (width result.w))))
    }
{
    let w = widths::of_float(f);
    let a = body.value(reg(src), w);
    body.e.with(each(BinOp::Xor), a, word::mask(w) / 2 + 1)
}
