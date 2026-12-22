// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rotates by a number and swapped bytes, as pairs of shifts that `simplify` may join.

ghost { from Rattle.machine.specs.Sizes use size, width };
ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.specs.Ops use bin, un };
ghost { from Rattle.mid.types use BinOp, LaneOp, Operand, UnOp, VectorOp };
ghost {
  from Rattle.vector.specs.Groups use
    GotAt, Held, Held as Owned, Ready as IsReady, Shaped, TurnedHalves, Wrote, group_of
};
ghost { from Rattle.vector.specs.Turns.Moment use Pure, Set, Stays, turns, value_of };
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from RattleLemmas.Widths use bits, w32, w64 };
ghost { from RattleLemmas.Words use swap_bytes as swapped, truncate as cut };

use crate::body::Body;
use crate::groups::{Emitter, Group, each};
use machine::{Size, Width};
use mid::{BinOp, Operand, Reg, VectorOp};
use mid_func::operand::reg;
use support::word;

/// Whether a rotate by `count` moves the bits of a lane.
fn turns(w: Width, count: u64) -> bool
    ensures { result ≡ true → (0 < count) × (count < bits (width w)) }
{
    0 < count && count < word::bits(w) as u64
}

/// Each lane of width `w`, turned left by a count that is above 0 and below the width.
pub fn rotated(e: &mut Emitter, w: Width, a: Group, count: u64) -> Group
    requires { IsReady e.old × Held e.old a }
    ensures {
        Shaped e.new result a.w
        × Wrote e.old e.new (λ φ ρ ρ'.
          (0 < count)
          × (count < bits (width w))
          × GotAt e.old.turns φ ρ ρ'
              (group_of result)
              (LaneOp.Vector VectorOp.Rol)
              w
              (group_of a)
              count)
    }
{
    if !turns(w, count) {
        e.need(false);
        return a;
    }
    let up = e.shift_lanes(VectorOp::Shl, w, a, count);
    let down = e.shift_lanes(VectorOp::Shr, w, a, word::bits(w) as u64 - count);
    e.wordwise(each(BinOp::Or), up, down)
}

/// The row of a rotate by a number.
pub fn rotate(b: &mut Body, s: Size, lhs: Operand, count: u64, w: Width) -> Group
    requires { Set b.old }
    ensures {
        Owned b.new.e result
        × Pure b.old b.new (λ σ μ ρ ρ'.
          Stays σ μ ρ lhs
          → Carries (turns σ) ρ' (group_of result) (λ j.
            bin BinOp.Rol (size s) (cut (size s) (value_of σ μ lhs j)) (cut (size s) count)))
    }
{
    b.e.need(w == word::width_of(s));
    let a = b.value(lhs, w);
    rotated(&mut b.e, w, a, count)
}

/// Turns each lane of 32 bits by half, and then each half.
fn halves_turned(e: &mut Emitter, a: Group) -> Group
    requires { IsReady e.old × Held e.old a }
    ensures {
        Shaped e.new result a.w
        × Wrote e.old e.new
            (λ φ ρ ρ'. TurnedHalves e.old.turns φ ρ ρ' (group_of result) (group_of a))
    }
{
    let half = rotated(e, Width::W32, a, 16);
    rotated(e, Width::W16, half, 8)
}

/// The bytes of each lane of 32 bits in the opposite order.
fn four_swapped(e: &mut Emitter, a: Group) -> Group
    requires { IsReady e.old × Held e.old a × (a.w ≡ Width.W32) }
    ensures {
        Shaped e.new result a.w
        × Wrote e.old e.new (λ φ ρ ρ'. (f : ℕ → ℕ)
            → Carries e.old.turns ρ (group_of a) f
            → Carries e.old.turns ρ' (group_of result) (λ j. swapped 4 (cut w32 (f j))))
    }
{
    halves_turned(e, a)
}

/// The bytes of each lane of 64 bits in the opposite order.
fn eight_swapped(e: &mut Emitter, a: Group) -> Group
    requires { IsReady e.old × Held e.old a × (a.w ≡ Width.W64) }
    ensures {
        Shaped e.new result a.w
        × Wrote e.old e.new (λ φ ρ ρ'. (f : ℕ → ℕ)
            → Carries e.old.turns ρ (group_of a) f
            → Carries e.old.turns ρ' (group_of result) (λ j. swapped 8 (cut w64 (f j))))
    }
{
    let whole = rotated(e, Width::W64, a, 32);
    halves_turned(e, whole)
}

/// The row of bytes in the opposite order.
pub fn swap(b: &mut Body, s: Size, src: Reg) -> Group
    requires { Set b.old }
    ensures {
        Owned b.new.e result
        × Pure b.old b.new (λ σ μ ρ ρ'.
          Stays σ μ ρ (Operand.Reg src)
          → Carries
              (turns σ)
              ρ'
              (group_of result)
              (λ j. un UnOp.SwapBytes (size s) (cut (size s) (value_of σ μ (Operand.Reg src) j))))
    }
{
    let a = b.value(reg(src), word::width_of(s));
    match s {
        Size::S32 => four_swapped(&mut b.e, a),
        Size::S64 => eight_swapped(&mut b.e, a),
    }
}
