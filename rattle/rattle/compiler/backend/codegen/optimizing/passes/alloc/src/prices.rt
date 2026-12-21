// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a bundle that is split costs with each register, over a list of regions that is ordered so
//! that each comes before its parent.

ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };

use crate::splitter::NEVER;
use wide_low::BLOCKS;

/// The least cost where a region is in the register and where it is in the slot: of it and those
/// below it, or of those below alone.
#[derive(Clone, Copy)]
pub struct Cost {
    pub held: u64,
    pub spilled: u64,
}

const FREE: Cost = Cost {
    held: 0,
    spilled: 0,
};

impl Cost {
    fn add(&mut self, other: Cost) {
        self.held = self.held.saturating_add(other.held);
        self.spilled = self.spilled.saturating_add(other.spilled);
    }
}

/// What the prices read of a region that is listed.
#[derive(Clone, Copy)]
pub struct Row {
    /// The parent's place in the list.
    pub up: u32,
    pub is_written_below: bool,
    pub busy: u64,
    pub uses: u64,
    pub writes: u64,
    pub ins: u64,
    pub outs: u64,
    /// What the regions below add, for a store where the register is left and for one after each
    /// write. Both are 0 between two prices.
    pub below: [Cost; 2],
}

impl Row {
    pub fn new(
        up: u32,
        is_written_below: bool,
        busy: u64,
        uses: u64,
        writes: u64,
        ins: u64,
        outs: u64,
    ) -> Row {
        Row {
            up,
            is_written_below,
            busy,
            uses,
            writes,
            ins,
            outs,
            below: [FREE; 2],
        }
    }

    pub fn cost(&self, set: u64, through: bool) -> Cost {
        let below = self.below[through as usize];
        let stores = if through { self.writes } else { 0 };
        Cost {
            held: if self.busy & set != 0 {
                NEVER
            } else {
                stores.saturating_add(below.held)
            },
            spilled: self.uses.saturating_add(below.spilled),
        }
    }

    /// Its cost in the slot, below a region in the register.
    pub fn if_spilled(&self, cost: Cost, through: bool) -> u64 {
        let stores = if through { 0 } else { self.ins };
        cost.spilled
            .saturating_add(self.outs)
            .saturating_add(stores)
    }

    /// Its cost in the register, below a region in the slot.
    pub fn if_held(&self, cost: Cost, through: bool) -> u64 {
        let stores = if through || !self.is_written_below {
            0
        } else {
            self.outs
        };
        cost.held.saturating_add(self.ins).saturating_add(stores)
    }

    /// What it costs below a region in the register, and below one in the slot.
    fn for_parent(&self, cost: Cost, through: bool) -> Cost {
        Cost {
            held: cost.held.min(self.if_spilled(cost, through)),
            spilled: cost.spilled.min(self.if_held(cost, through)),
        }
    }
}

#[derive(Drop)]
pub struct Prices {
    pub rows: [Row; BLOCKS],
    pub len: usize,
}

impl Prices {
    pub fn clear(&mut self) {
        self.len = 0;
    }

    pub fn push(&mut self, row: Row) {
        if self.len < BLOCKS {
            self.rows[self.len] = row;
            self.len += 1;
        }
    }

    /// The last region listed, which is region 0.
    fn top(&self) -> usize
        ensures { result < BLOCKS }
    {
        self.len.saturating_sub(1) % BLOCKS
    }

    /// The least cost with the register, with a store where it is left and with one after each
    /// write.
    pub fn price(&mut self, set: u64) -> (u64, u64) {
        for k in 1..self.len {
            let row = &mut self.rows[(k - 1) % BLOCKS];
            let late = row.for_parent(row.cost(set, false), false);
            let through = row.for_parent(row.cost(set, true), true);
            row.below = [FREE; 2];
            let up = &mut self.rows[row.up as usize % BLOCKS];
            up.below[0].add(late);
            up.below[1].add(through);
        }
        let last = self.top();
        let top = &mut self.rows[last];
        let late = top.cost(set, false);
        let through = top.cost(set, true);
        top.below = [FREE; 2];
        (
            late.held.min(late.spilled),
            through.held.min(through.spilled),
        )
    }

    /// Keeps in the rows what the regions below each add with the register. No other price follows.
    pub fn keep(&mut self, set: u64, through: bool) {
        for k in 1..self.len {
            let row = &self.rows[(k - 1) % BLOCKS];
            let part = row.for_parent(row.cost(set, through), through);
            self.rows[row.up as usize % BLOCKS].below[through as usize].add(part);
        }
    }

    /// The row of the nth region listed.
    pub fn row(&self, nth: usize) -> &Row {
        &self.rows[nth % BLOCKS]
    }

    /// What the accesses cost in the regions where the register is in use, which no split avoids.
    /// Returns it with the registers of `rest` that are in use in the same regions.
    pub fn floor(&self, set: u64, rest: u64) -> (u64, u64) {
        let mut cost = 0u64;
        let mut alike = rest;
        for k in 0..self.len {
            let row = &self.rows[k % BLOCKS];
            if row.busy & set != 0 {
                cost = cost.saturating_add(row.uses);
                alike &= row.busy;
            } else {
                alike &= !row.busy;
            }
        }
        (cost, alike)
    }
}
