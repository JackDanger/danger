// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Limits the evaluation of one term. A remembered value counts as if it were worked out again, so
//! the outcome doesn't depend on what was evaluated before.

ghost { from Rattle.limits.specs.TheConstants use MAX_EVALUATION_DEPTH };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use limits::{MAX_EVALUATION_DEPTH, MAX_EVALUATION_STEPS};

#[derive(Clone, Copy)]
pub struct Effort {
    height: u16,
    steps: u16,
}

pub const NO_EFFORT: Effort = Effort {
    height: 0,
    steps: 0,
};

#[derive(Clone, Copy)]
pub struct Meter {
    deepest: u32,
    steps: u32,
}

impl Meter {
    #[never_panics]
    pub fn new() -> Meter {
        Meter {
            deepest: 0,
            steps: 0,
        }
    }

    /// The depth at which a new evaluation begins, so that it nests at most `most` deep.
    #[inline]
    #[never_panics]
    pub fn begin(&mut self, most: u32) -> u32
        ensures {
            (result ≡ 0 → 128 ≤ most)
            × (0 < result → (result + most ≡ 128) × (self.new.deepest ≡ 0))
        }
    {
        if most >= MAX_EVALUATION_DEPTH {
            return 0;
        }
        self.deepest = 0;
        self.steps = 0;
        MAX_EVALUATION_DEPTH - most
    }

    /// Starts on a term, unless that passes a limit. One at depth 0 begins a new evaluation.
    #[inline]
    #[never_panics]
    pub fn step(&mut self, depth: u32) -> Option<Meter>
        ensures deepest {
            IfSome result λ before.
              (before.deepest ≡ self.old.deepest)
              × (self.new.deepest ≡ depth)
              × (depth < MAX_EVALUATION_DEPTH)
        }
        ensures steps {
            IfSome result λ before.
              (0 < depth → before.steps ≡ self.old.steps)
              × (before.steps ≤ self.new.steps)
              × (self.new.steps ≤ 2 ^ 14)
        }
    {
        if depth == 0 {
            self.steps = 0;
        }
        let before = self.start(depth);
        if self.repeat(
            Effort {
                height: 0,
                steps: 1,
            },
            depth,
        ) {
            Some(before)
        } else {
            None
        }
    }

    #[inline]
    #[never_panics]
    pub fn start(&mut self, depth: u32) -> Meter
        ensures deepest { (result.deepest ≡ self.old.deepest) × (self.new.deepest ≡ depth) }
        ensures steps { (result.steps ≡ self.old.steps) × (self.new.steps ≡ self.old.steps) }
    {
        let before = *self;
        self.deepest = depth;
        before
    }

    /// For a term that was evaluated within the limits.
    #[inline]
    #[never_panics]
    pub fn stop(&mut self, before: Meter, depth: u32) -> Effort
        requires deepest {
            (depth ≤ self.old.deepest) × (self.old.deepest < MAX_EVALUATION_DEPTH)
        }
        requires steps { (before.steps ≤ self.old.steps) × (self.old.steps ≤ 2 ^ 14) }
        ensures deepest { self.new.deepest ≡ max self.old.deepest before.deepest }
        ensures height { depth + result.height ≡ self.old.deepest }
        ensures steps { self.new.steps ≡ self.old.steps }
        ensures counted { before.steps + result.steps ≡ self.old.steps }
    {
        let height = (self.deepest - depth) as u16;
        let steps = (self.steps - before.steps) as u16;
        self.deepest = self.deepest.max(before.deepest);
        Effort { height, steps }
    }

    /// Says whether it is still within the limits.
    #[inline]
    #[never_panics]
    pub fn repeat(&mut self, effort: Effort, depth: u32) -> bool
        ensures deepest {
            IsTrue result
            → (depth + effort.height < MAX_EVALUATION_DEPTH)
              × (self.new.deepest ≡ max self.old.deepest (depth + effort.height))
        }
        ensures steps {
            IsTrue result → (self.old.steps ≤ self.new.steps) × (self.new.steps ≤ 2 ^ 14)
        }
    {
        let reached = depth.saturating_add(effort.height as u32);
        self.deepest = self.deepest.max(reached);
        self.steps = self.steps.saturating_add(effort.steps as u32);
        reached < MAX_EVALUATION_DEPTH && self.steps <= MAX_EVALUATION_STEPS
    }
}
