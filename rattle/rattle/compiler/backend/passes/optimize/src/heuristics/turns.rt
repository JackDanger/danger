// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Weighs a turn of each loop. A call matters less in a long turn, since that runs less often.

use super::sites::{LOOP_STEPS, Site};

/// One turn of a loop.
#[derive(Clone, Copy)]
struct Turn {
    /// The loop around it, and the rarity before it and at its top.
    outer: usize,
    entry: u32,
    top: u32,
    cost: u32,
}

/// A function's loops, each after the one around it. The first stands for what is in no loop.
#[derive(Drop)]
pub struct Turns {
    all: Vec<Turn>,
}

impl Turns {
    pub fn new() -> Self {
        let mut turns = Turns { all: Vec::new() };
        turns.open(0, 0, 0);
        turns
    }

    /// Gives the new loop's number.
    pub fn open(&mut self, outer: usize, entry: u32, top: u32) -> usize {
        let number = self.all.len();
        self.all.push(Turn {
            outer,
            entry,
            top,
            cost: 0,
        });
        number
    }

    /// What runs no more often than the code around the loop doesn't count.
    pub fn add(&mut self, home: usize, cost: u32, rarity: u32) {
        if let Some(turn) = self.all.get_mut(home) {
            let steps = rarity.saturating_sub(turn.top);
            if steps < LOOP_STEPS {
                let share = cost.saturating_mul(1 << LOOP_STEPS) >> steps;
                turn.cost = turn.cost.saturating_add(share);
            }
        }
    }

    /// Adds each loop to the one around it, and tells the sites.
    pub fn tell(mut self, sites: &mut [Site]) {
        let mut next = self.all.len();
        'loops: while let Some(inner) = next.checked_sub(1)
            && let Some(turn) = self.all.get(inner).copied()
        {
            // The sum is in eighths, and the loop is taken to run eight times.
            if inner > 0 {
                self.add(turn.outer, turn.cost, turn.entry);
            }
            next = inner;
        }
        'sites: for site in sites.iter_mut() {
            if site.home > 0
                && let Some(turn) = self.all.get(site.home)
            {
                site.turn = turn.cost >> LOOP_STEPS;
            }
        }
    }
}
