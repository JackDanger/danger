// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Saturating sums and differences of unsigned numbers. Lanes of 32 bits have no line for them, so
//! they take the lesser of two numbers first.

ghost { from Prim.Native.Nat use min };
ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.mid.types use Cond, LaneOp };
ghost { from Rattle.vector.specs.Groups use Held, Ready as IsReady, Shaped, Wrote, group_of };
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from RattleLemmas.Widths use bits };
ghost { from RattleLemmas.Words use truncate as cut };

use crate::groups::{Emitter, Group, each, vector};
use machine::Width;
use mid::{BinOp, Cond, LaneOp, LaneSet, VectorOp};
use mid_func::lanes;
use support::word;

fn lesser() -> LaneOp
    ensures { result ≡ LaneOp.Choose Cond.Ult }
{
    LaneOp::Choose { cond: Cond::Ult }
}

fn is_long(w: Width) -> bool {
    matches!(w, Width::W32)
}

pub fn has(set: &LaneSet, op: VectorOp, w: Width) -> bool {
    if is_long(w) {
        return lanes::has(set, lesser(), w);
    }
    lanes::has(set, vector(op), w)
}

pub fn sum(e: &mut Emitter, x: Group, y: Group) -> Group
    requires { IsReady e.old × Held e.old x × Shaped e.old y x.w }
    ensures {
        Shaped e.new result x.w
        × Wrote e.old e.new (λ φ ρ ρ'. (f g : ℕ → ℕ)
            → Carries e.old.turns ρ (group_of x) f
            → Carries e.old.turns ρ (group_of y) g
            → Carries e.old.turns ρ' (group_of result) (λ j.
              min (cut (width x.w) (f j) + cut (width x.w) (g j)) (2 ^ bits (width x.w) - 1)))
    }
{
    if !is_long(x.w) {
        return e.wordwise(vector(VectorOp::AddClamped), x, y);
    }
    let room = e.with(each(BinOp::Xor), y, word::mask(x.w));
    let fits = e.wordwise(lesser(), x, room);
    e.wordwise(each(BinOp::Add), fits, y)
}

pub fn difference(e: &mut Emitter, x: Group, y: Group) -> Group
    requires { IsReady e.old × Held e.old x × Shaped e.old y x.w }
    ensures {
        Shaped e.new result x.w
        × Wrote e.old e.new (λ φ ρ ρ'. (f g : ℕ → ℕ)
            → Carries e.old.turns ρ (group_of x) f
            → Carries e.old.turns ρ (group_of y) g
            → Carries e.old.turns ρ' (group_of result)
                (λ j. cut (width x.w) (f j) - cut (width x.w) (g j)))
    }
{
    if !is_long(x.w) {
        return e.wordwise(vector(VectorOp::SubClamped), x, y);
    }
    let taken = e.wordwise(lesser(), x, y);
    e.wordwise(each(BinOp::Sub), x, taken)
}
