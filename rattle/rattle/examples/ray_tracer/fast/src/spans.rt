// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Stretches of time.

use crate::rays::Meeting;
use lanes::Floats;

ghost { from Rattle.fast.specs.Refines use IsTime };
ghost { from Rattle.fast.specs.Shapes use Begins, IsBetween, IsOverlap };

#[derive(Clone, Copy)]
pub struct Span {
    pub enter: Floats,
    pub exit: Floats,
}

impl<level l> Span
where
    l >= 1,
    logic l
{
    #[inline(always)]
    pub fn between(a: Floats, b: Floats) -> Span
        ensures { IsBetween a b result }
    {
        Span {
            enter: a.min(b),
            exit: a.max(b),
        }
    }

    #[inline(always)]
    pub fn and(self, other: Span) -> Span
        ensures { IsOverlap self other result }
    {
        Span {
            enter: self.enter.max(other.enter),
            exit: self.exit.min(other.exit),
        }
    }

    /// Its first moment from 0 to `end`. A NaN loses both comparisons, so it can't wake a lane.
    #[inline(always)]
    pub fn before(self, end: Floats) -> Meeting
        ensures { (i : ℕ) → IsTime (end i) → Begins self i (end i) (result.met i) (result.t i) }
    {
        // With a plain 0.0 this would take two instructions.
        let t = self.enter.max(Floats::all(-0.0));
        Meeting {
            met: t.below(self.exit.min(end)),
            t,
        }
    }
}
