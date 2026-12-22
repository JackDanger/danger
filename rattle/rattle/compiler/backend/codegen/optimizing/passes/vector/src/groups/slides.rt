// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lanes that move up by a number of places, across words.

ghost { from Rattle.mid.specs.Meaning use operand };
ghost {
  from Rattle.vector.specs.Groups use
    Held, MovedUp, Older, OnBelow, Ready as IsReady, Shaped, Slid, Wrote, delayed, group_of,
    top_lane
};
ghost { from Rattle.vector_theory.specs.Carries use Carries };

use crate::groups::{Emitter, Group};
use machine::Width;
use mid::{Inst, LaneOp, Operand, Reg};
use support::word;

impl Emitter<'_> {
    /// Each turn's lane from the turn before. The first turn's is the top lane of `before`.
    pub fn slid(&mut self, before: Operand, a: Group) -> Group
        requires { IsReady self.old × Held self.old a × Older self.old before }
        ensures {
            Shaped self.new result a.w
            × Wrote self.old self.new (λ φ ρ ρ'. (f : ℕ → ℕ)
                → Carries self.old.turns ρ (group_of a) f
                → Carries self.old.turns ρ'
                    (group_of result)
                    (delayed (top_lane a.w (operand ρ before)) f))
        }
    {
        self.must_fill(a.w);
        slid_words(self, before, a)
    }
}

/// For each word, the operation on the word below it and on the word.
fn on_below(e: &mut Emitter, op: LaneOp, before: Operand, a: Group) -> Group
    requires { IsReady e.old × Held e.old a × Older e.old before }
    ensures {
        Shaped e.new result a.w
        × Wrote e.old e.new (λ φ ρ ρ'. OnBelow e.old.turns φ ρ ρ' result op before a)
    }
{
    let made = e.fresh(a.w, 1);
    let q_end = e.words(a.w);
    for q in 0..q_end {
        let low = a.below(before, q);
        e.line(op, Width::W64, made.word(q), low, a.word(q));
    }
    let _kept = q_end; // The loop's invariant reads this.
    made
}

fn moved_up(e: &mut Emitter, before: Operand, a: Group) -> Group
    requires { IsReady e.old × Held e.old a × Older e.old before }
    ensures {
        Shaped e.new result a.w
        × Wrote e.old e.new (λ φ ρ ρ'. MovedUp e.old.turns ρ ρ' result before a)
    }
{
    let made = e.fresh(a.w, 1);
    let q_end = e.words(a.w);
    for q in 0..q_end {
        let dst = Reg {
            id: made.first.id + q,
        };
        let src = a.below(before, q);
        e.put(Inst::Move { dst, src });
    }
    let _kept = q_end; // The loop's invariant reads this.
    made
}

/// Each word has the top lane of the word below it, and then its own lanes.
fn slid_words(e: &mut Emitter, before: Operand, a: Group) -> Group
    requires { IsReady e.old × Held e.old a × Older e.old before }
    ensures {
        Shaped e.new result a.w
        × Wrote e.old e.new (λ φ ρ ρ'. Slid e.old.turns ρ ρ' result before a)
    }
{
    if a.w == Width::W64 {
        return moved_up(e, before, a);
    }
    let skip = 8 - word::bytes(a.w);
    on_below(e, LaneOp::Slide { skip: skip as u8 }, before, a)
}
