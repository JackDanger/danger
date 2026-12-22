// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Casts between the formats of floats, from floats to integers, and from integers to doubles.

ghost { from Rattle.machine.specs.Sizes use format, size };
ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.specs.Floats use to_int };
ghost { from Rattle.mid.types use Operand };
ghost { from Rattle.vector.specs.Groups use Held as Owned, group_of };
ghost { from Rattle.vector.specs.Turns.Moment use Pure, Set, Stays, turns, value_of };
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from RattleIeee.Float use binary64 };
ghost { from RattleLemmas.Floats use convert, from_int, other_format as other };
ghost { from RattleLemmas.Widths use width_of as float_width };
ghost { from RattleLemmas.Words use truncate as cut };

use crate::body::Body;
use crate::groups::{Group, vector};
use machine::{Float, Size, Width};
use mid::{Reg, VectorOp};
use mid_func::operand::reg;

fn is_word(s: Size) -> bool
    ensures { result ≡ true → s ≡ Size.S32 }
{
    s == Size::S32
}

/// Whether a number of this size that is at most `most` reads the same in 32 bits.
fn fits_word(s: Size, most: u64) -> bool
    ensures { result ≡ true → (s ≡ Size.S32) ⊎ (most ≤ 2147483647) }
{
    is_word(s) || most <= 0x7fff_ffff
}

/// A float of the other format, in the format `to`.
pub fn converted(b: &mut Body, to: Float, src: Reg) -> Group
    requires { Set b.old }
    ensures {
        Owned b.new.e result
        × Pure b.old b.new (λ σ μ ρ ρ'.
          Stays σ μ ρ (Operand.Reg src)
          → Carries (turns σ) ρ' (group_of result) (λ j.
            convert
              (format to)
              (cut (float_width (other (format to))) (value_of σ μ (Operand.Reg src) j))))
    }
{
    match to {
        Float::F32 => {
            let a = b.value(reg(src), Width::W64);
            b.e.packed(VectorOp::NarrowFloats, a)
        }
        Float::F64 => {
            let a = b.value(reg(src), Width::W32);
            b.e.parted(VectorOp::WidenFloatLow, VectorOp::WidenFloatHigh, a, a)
        }
    }
}

/// A float as an integer of 32 bits.
pub fn truncated(b: &mut Body, f: Float, s: Size, src: Reg) -> Group
    requires { Set b.old }
    ensures {
        Owned b.new.e result
        × Pure b.old b.new (λ σ μ ρ ρ'.
          Stays σ μ ρ (Operand.Reg src)
          → Carries (turns σ) ρ' (group_of result) (λ j.
            to_int μ.m₀.space.floats
              (format f)
              (size s)
              (cut (float_width (format f)) (value_of σ μ (Operand.Reg src) j))))
    }
{
    b.e.need(is_word(s));
    match f {
        Float::F32 => {
            let a = b.value(reg(src), Width::W32);
            b.e.wordwise(vector(VectorOp::FloatToInt), a, a)
        }
        Float::F64 => {
            let a = b.value(reg(src), Width::W64);
            b.e.packed(VectorOp::DoublesToInts, a)
        }
    }
}

/// An integer that 32 bits hold, as a double.
pub fn to_double(b: &mut Body, s: Size, src: Reg) -> Group
    requires { Set b.old }
    ensures {
        Owned b.new.e result
        × Pure b.old b.new (λ σ μ ρ ρ'.
          Stays σ μ ρ (Operand.Reg src)
          → Carries
              (turns σ)
              ρ'
              (group_of result)
              (λ j. from_int binary64 (size s) (cut (size s) (value_of σ μ (Operand.Reg src) j))))
    }
{
    let most = b.most(reg(src));
    b.e.need(fits_word(s, most));
    let a = b.value(reg(src), Width::W32);
    b.e.parted(VectorOp::IntToDoubleLow, VectorOp::IntToDoubleHigh, a, a)
}
