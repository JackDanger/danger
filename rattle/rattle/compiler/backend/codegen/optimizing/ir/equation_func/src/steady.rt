// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Equations of two general registers that hold where every block starts. No block lists them.

ghost {
  from Rattle.equation_func.specs.Keeping use
    FindsAfter, FindsBefore, Found, steady_regs, steady_rows
};

use crate::locs::SLOTS;

/// A register of each function.
#[derive(Clone, Copy)]
pub struct Both {
    pub before: u32,
    pub after: u32,
}

const ROWS: usize = wide_limits::STEADY_EQUATIONS;

const REGS: usize = SLOTS / 2;

/// The equations are `rows[..len]`. `of_before` and `of_after` give the row of a register, where
/// that row is in use and names it.
#[derive(Drop)]
pub struct Steady {
    pub rows: [Both; ROWS],
    pub len: usize,
    pub of_before: [u32; REGS],
    pub of_after: [u32; REGS],
}

impl Steady {
    pub fn fits(&self) -> bool
        ensures { result ≡ true → self.now.len ≤ steady_rows }
    {
        self.len <= ROWS
    }

    pub fn with_before(&self, n: usize) -> Option<Both>
        requires { (self.now.len ≤ steady_rows) × (n < steady_regs) }
        ensures { FindsBefore self.now n result }
    {
        let row = self.of_before[n] as usize;
        if row < self.len && self.rows[row].before as usize == n {
            Some(self.rows[row])
        } else {
            None
        }
    }

    pub fn with_after(&self, n: usize) -> Option<Both>
        requires { (self.now.len ≤ steady_rows) × (n < steady_regs) }
        ensures { FindsAfter self.now n result }
    {
        let row = self.of_after[n] as usize;
        if row < self.len && self.rows[row].after as usize == n {
            Some(self.rows[row])
        } else {
            None
        }
    }

    /// Returns whether it took the equation, which it does if there is room and neither register
    /// has one.
    pub fn add(&mut self, both: Both) -> bool {
        let (x, l) = (both.before as usize % REGS, both.after as usize % REGS);
        if self.len >= ROWS || self.with_before(x).is_some() || self.with_after(l).is_some() {
            return false;
        }
        self.rows[self.len] = both;
        self.of_before[x] = self.len as u32;
        self.of_after[l] = self.len as u32;
        self.len += 1;
        true
    }

    /// Whether both registers of the row lead back to it.
    pub fn is_found(&self, row: usize) -> bool
        requires { row < steady_rows }
        ensures { result ≡ true → Found self.now row }
    {
        let Both { before, after } = self.rows[row];
        self.of_before[before as usize % REGS] as usize == row
            && self.of_after[after as usize % REGS] as usize == row
    }
}
