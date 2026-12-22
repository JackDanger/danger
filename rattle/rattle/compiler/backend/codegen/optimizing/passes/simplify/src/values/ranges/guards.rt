// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a test says of a register, in the blocks that only one of its ways leads to. A counter's
//! step is seen not to wrap by such a test.

ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.simplify.specs.Walk.Known use Ordered, k_of };

use crate::analyses::Analyses;
use crate::values::known;
use crate::values::known::Known;
use ids::Label;
use mid::{BLOCKS, REGS, Reg};

/// A bound, and the places in the tree of dominators where it holds.
#[derive(Clone, Copy)]
pub struct Guard {
    pub first: u32,
    pub end: u32,
    pub bound: u64,
}

#[derive(Drop)]
pub struct Guards {
    pub least: [Guard; REGS],
    pub most: [Guard; REGS],
}

const NO_GUARD: Guard = Guard {
    first: 0,
    end: 0,
    bound: 0,
};

/// The block's place in the tree of dominators.
pub fn place_of(a: &Analyses, b: Label) -> u32 {
    a.dom.first[b.id as usize % BLOCKS]
}

impl Guard {
    fn holds_at(self, place: u32) -> bool {
        self.first <= place && place < self.end
    }

    /// A guard that holds further up stays, and so does one whose place a test that tells nothing
    /// would take.
    fn renewed(self, new: Guard, tells: bool) -> Guard {
        if self.first == new.first || (tells && !self.holds_at(new.first)) {
            new
        } else {
            self
        }
    }
}

impl Guards {
    pub fn forget(&mut self, row: usize)
        requires { row < REGS }
    {
        self.least[row] = NO_GUARD;
        self.most[row] = NO_GUARD;
    }

    /// Notes that `k` holds of the register wherever `way` has been taken.
    pub fn note(&mut self, a: &Analyses, reg: Reg, way: Label, k: Known) {
        let first = place_of(a, way);
        let end = first.saturating_add(a.dom.size[way.id as usize % BLOCKS]);
        let row = reg.id as usize % REGS;
        let bound = k.lo;
        self.least[row] = self.least[row].renewed(Guard { first, end, bound }, bound > 0);
        let bound = k.hi;
        self.most[row] = self.most[row].renewed(Guard { first, end, bound }, bound < u64::MAX);
    }

    pub fn narrowed(&self, reg: Reg, place: u32, k: Known) -> Known
        requires { Ordered (k_of k) }
        ensures { Ordered (k_of result) }
    {
        let row = reg.id as usize % REGS;
        let (least, most) = (self.least[row], self.most[row]);
        let lo = if least.holds_at(place) {
            least.bound
        } else {
            0
        };
        let hi = if most.holds_at(place) {
            most.bound
        } else {
            u64::MAX
        };
        if lo <= k.lo && k.hi <= hi || hi < k.lo || k.hi < lo || hi < lo {
            return k;
        }
        k.meet(known::range(lo, hi))
    }
}
