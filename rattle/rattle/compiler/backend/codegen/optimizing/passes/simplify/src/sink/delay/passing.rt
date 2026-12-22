// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The loads that may wait past a store, since it writes other bytes.

use super::sets::{least, without_least};
use crate::sink::check::passes;
use crate::sink::{EMPTY, LINES, Plan, Set, add, is_load};
use mid::{Func, INSTS, Inst};

/// A load waits past so many stores of its own block.
const MAX_PASSED: usize = 4;

/// The lines further down in a block that write memory.
#[derive(Clone, Copy)]
pub struct Writes {
    lines: [Inst; MAX_PASSED],
    count: usize,
}

impl Writes {
    pub fn new() -> Writes {
        Writes {
            lines: [Inst::Nop; MAX_PASSED],
            count: 0,
        }
    }

    pub fn add(&mut self, line: Inst) {
        if self.count < MAX_PASSED {
            self.lines[self.count] = line;
        }
        self.count = self.count.saturating_add(1);
    }

    /// Whether the line is a load that has to run before them.
    pub fn stop(&self, line: &Inst) -> bool {
        if !is_load(line) {
            return false;
        }
        if self.count > MAX_PASSED {
            return true;
        }
        for k in 0..self.count {
            if !passes(line, &self.lines[k]) {
                return true;
            }
        }
        false
    }
}

/// Those of the loads that have to run before a line that writes memory.
pub fn stopped_by(f: &Func, plan: &Plan, loads: Set, line: &Inst) -> Set {
    if !matches!(*line, Inst::Store { .. }) {
        return loads;
    }
    let (mut stopped, mut left) = (EMPTY, loads);
    for counter in 0..LINES {
        let Some(k) = least(left) else {
            break;
        };
        if !passes(&f.insts[plan.rows[k] as usize % INSTS], line) {
            add(&mut stopped, k);
        }
        left = without_least(left);
    }
    stopped
}
