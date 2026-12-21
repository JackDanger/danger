// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lanes of a word to which each turn adds a register.

ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.vector.specs.Groups use Shaped, Wrote, group_of, out_of, regs_of };
ghost { from Rattle.vector.specs.Turns.Moment use Keeps, Set, way_of };
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from Rattle.vector_theory.specs.Way use turn_of };

use crate::body::Body;
use crate::groups::{Group, each};
use machine::Width;
use mid::{BinOp, Reg};
use mid_func::operand::{imm, reg};

impl Body<'_> {
    /// What each lane's turn adds. It is the same in all wide turns, so a later pass lifts it.
    fn paces(&mut self, per: Reg, w: Width) -> Group
        requires { Set self.old }
        ensures {
            Shaped self.new.e result w
            × Keeps self.old self.new
            × Wrote self.old.e self.new.e (λ φ ρ ρ'.
              Carries self.old.e.turns ρ'
                (group_of result)
                (λ j. turn_of (way_of self.old.trip) self.old.e.turns j * ρ per.id))
        }
    {
        let all = self.e.splat(reg(per), w);
        let ramp = self.ramp(1, w);
        self.e.wordwise(each(BinOp::Mul), all, ramp)
    }

    /// What the word holds as the wide turn begins.
    fn paced_now(&mut self, start: Reg, per: Reg) -> Reg
        requires {
            Set self.old × (Whole (out_of self.old.e) → start.id < regs_of self.old.e)
        }
        ensures {
            (Whole (out_of self.new.e) → result.id < regs_of self.new.e)
            × Keeps self.old self.new
            × Wrote self.old.e self.new.e (λ φ ρ ρ'.
              ρ' result.id % 2 ^ 64
              ≡ (ρ start.id + ρ self.old.done.id * (ρ per.id * self.old.trip.way)) % 2 ^ 64)
        }
    {
        let each_step = self.e.scalar(BinOp::Mul, per, imm(self.trip.way));
        let moved = self.e.scalar(BinOp::Mul, self.done, reg(each_step));
        self.e.scalar(BinOp::Add, moved, reg(start))
    }

    /// Lanes of 8 and of 64 bits have no product of one instruction.
    pub(super) fn paced(&mut self, start: Reg, per: Reg, w: Width) -> Group
        requires {
            Set self.old
            × (Whole (out_of self.old.e)
                → (start.id < regs_of self.old.e) × (per.id < regs_of self.old.e))
        }
        ensures {
            Shaped self.new.e result w
            × Keeps self.old self.new
            × Wrote self.old.e self.new.e (λ φ ρ ρ'.
              Carries self.old.e.turns ρ' (group_of result) (λ j.
                ρ start.id
                + ρ self.old.done.id * (ρ per.id * self.old.trip.way)
                + turn_of (way_of self.old.trip) self.old.e.turns j * ρ per.id))
        }
    {
        self.e.need(matches!(w, Width::W16 | Width::W32));
        let now = self.paced_now(start, per);
        let first = self.e.splat(reg(now), w);
        let ramp = self.paces(per, w);
        self.e.wordwise(each(BinOp::Add), first, ramp)
    }
}
