// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A group at another width.

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use LaneOp };
ghost {
  from Rattle.vector.specs.Groups use
    AtMost, Held, Ready as IsReady, Shaped, Wrote, group_of, half_of, twice_of
};
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from Rattle.vector_theory.specs.Lemmas.Carrying.Widths use Narrowed };
ghost { from RattleLemmas.Lanes use ones_if };
ghost { from RattleLemmas.Words use sign_extend as extend, truncate as cut };

use crate::groups::{Emitter, Group, each, is_wider, vector};
use machine::Width;
use mid::{BinOp, LaneOp, VectorOp};
use mid_func::lanes;
use mid_func::operand::imm;
use support::word;

impl Emitter<'_> {
    pub fn zero_extended(&mut self, a: Group) -> Group
        requires { IsReady self.old × Held self.old a × ¬ (a.w ≡ Width.W64) }
        ensures {
            Shaped self.new result (twice_of a.w)
            × Wrote self.old self.new (λ φ ρ ρ'. (f : ℕ → ℕ)
                → Carries self.old.turns ρ (group_of a) f
                → Carries self.old.turns ρ' (group_of result) (λ j. cut (width a.w) (f j)))
        }
    {
        let zero = self.splat(imm(0), a.w);
        self.zipped(a, zero)
    }

    pub fn sign_extended(&mut self, a: Group) -> Group
        requires { IsReady self.old × Held self.old a × ¬ (a.w ≡ Width.W64) }
        ensures {
            Shaped self.new result (twice_of a.w)
            × Wrote self.old self.new (λ φ ρ ρ'. (f : ℕ → ℕ)
                → Carries self.old.turns ρ (group_of a) f
                → Carries self.old.turns ρ'
                    (group_of result)
                    (λ j. extend (width a.w) (width (twice_of a.w)) (cut (width a.w) (f j))))
        }
    {
        self.parted(VectorOp::ExtendLow, VectorOp::ExtendHigh, a, a)
    }

    /// Lanes of half the width, each made by `op`.
    pub fn packed(&mut self, op: VectorOp, a: Group) -> Group
        requires { IsReady self.old × Held self.old a × ¬ (a.w ≡ Width.W8) }
        ensures {
            Shaped self.new result (half_of a.w)
            × Wrote self.old self.new (λ φ ρ ρ'.
              Narrowed self.old.turns φ ρ ρ' (group_of result) (LaneOp.Vector op) (group_of a))
        }
    {
        self.must_fill(lanes::half(a.w));
        let made = self.fresh(lanes::half(a.w), 1);
        let q_end = self.words(made.w);
        for q in 0..q_end {
            self.line(
                vector(op),
                made.w,
                made.word(q),
                a.word(2 * q),
                a.word(2 * q + 1),
            );
        }
        let _kept = q_end; // The loop's invariant reads this.
        made
    }

    /// The low halves of lanes that are at most `most`.
    pub fn halved(&mut self, a: Group, most: u64) -> Group
        requires { IsReady self.old × Held self.old a × ¬ (a.w ≡ Width.W8) }
        ensures {
            Shaped self.new result (half_of a.w)
            × Wrote self.old self.new (λ φ ρ ρ'. (f : ℕ → ℕ)
                → AtMost self.old.turns f most
                → Carries self.old.turns ρ (group_of a) f
                → Carries self.old.turns ρ' (group_of result) f)
        }
    {
        let w = lanes::half(a.w);
        if lanes::has(self.set, vector(VectorOp::Narrow), w) {
            return self.packed(VectorOp::Narrow, a);
        }
        if most <= word::mask(w) / 2 {
            return self.packed(VectorOp::PackSigned, a);
        }
        let small = if most <= word::mask(w) {
            a
        } else {
            self.with(each(BinOp::And), a, word::mask(w))
        };
        self.packed(VectorOp::Pack, small)
    }

    /// A value that is at most `most`, at another width. Wider lanes need all of its bits.
    pub fn resized(&mut self, a: Group, w: Width, most: u64) -> Group
        requires { IsReady self.old × Held self.old a }
        ensures {
            Shaped self.new result w
            × Wrote self.old self.new (λ φ ρ ρ'. (f : ℕ → ℕ)
                → AtMost self.old.turns f most
                → Carries self.old.turns ρ (group_of a) f
                → Carries self.old.turns ρ' (group_of result) f)
        }
    {
        if w == Width::W8 && a.w == Width::W32 && most > 0xff {
            let low = self.with(each(BinOp::And), a, 0xff);
            let halves = self.halved(low, 0xff);
            return self.halved(halves, 0xff);
        }
        let mut now = a;
        self.need(!is_wider(w, a.w) || most <= word::mask(a.w));
        while is_wider(w, now.w) {
            now = self.zero_extended(now);
        }
        while is_wider(now.w, w) {
            now = self.halved(now, most);
        }
        now
    }

    /// Lanes of all ones or 0, at another width.
    pub fn mask_resized(&mut self, mask: Group, w: Width) -> Group
        requires { IsReady self.old × Held self.old mask }
        ensures {
            Shaped self.new result w
            × Wrote self.old self.new (λ φ ρ ρ'. (t : ℕ → Bool)
                → Carries self.old.turns ρ (group_of mask) (λ j. ones_if (width mask.w) (t j))
                → Carries self.old.turns ρ' (group_of result) (λ j. ones_if (width w) (t j)))
        }
    {
        let mut now = mask;
        while is_wider(w, now.w) {
            now = self.zipped(now, now);
        }
        while is_wider(now.w, w) {
            let op = if lanes::has(self.set, vector(VectorOp::Narrow), lanes::half(now.w)) {
                VectorOp::Narrow
            } else {
                VectorOp::PackSigned
            };
            now = self.packed(op, now);
        }
        now
    }
}
