// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the search for splits found in a round: the regions in which a bundle with a slot is in a
//! register, and the moves between the two.

ghost { from Rattle.register_alloc.specs.TheConstants use vregs-MAX_VREGS as MAX_VREGS };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };

use crate::graph::row;
use crate::order::Link;
use crate::regions::Region;
use crate::vregs::{MAX_VREGS, VReg};
use ids::{Label, Run};
use wide_low::BLOCKS;

/// The regions held in a register, over all the splits of a round. A split that finds no room in
/// this table or the next is not made.
const PINS: usize = wide_limits::SPLITS;

/// The moves, over all the splits of a round.
pub const SHIFTS: usize = wide_limits::SPLITS;

#[derive(Clone, Copy)]
pub struct Split {
    /// The register, as its bit in a set of registers.
    pub bit: u32,
    /// Each write in the register is stored at once, so that the slot is always current.
    pub writes_through: bool,
    /// A run of `pins`, the regions where the bundle is in the register, in falling order.
    pub regions: Run,
}

const WHOLE: Split = Split {
    bit: 0,
    writes_through: false,
    regions: Run { first: 0, len: 0 },
};

/// At each end of a block the stores come before the loads.
#[derive(Clone, Copy, PartialEq)]
pub enum When {
    StoreAtStart,
    LoadAtStart,
    StoreAtEnd,
    LoadAtEnd,
}

impl When {
    pub fn stores(self) -> bool {
        match self {
            When::StoreAtStart | When::StoreAtEnd => true,
            When::LoadAtStart | When::LoadAtEnd => false,
        }
    }
}

/// A move of a bundle between its register and its slot.
#[derive(Clone, Copy)]
pub struct Shift {
    pub bundle: VReg,
    pub when: When,
    pub next: Link,
}

#[derive(Drop)]
pub struct Splits {
    pub of: [Split; MAX_VREGS],
    pub pins: [Region; PINS],
    pub npins: usize,
    pub shifts: [Shift; SHIFTS],
    pub nshifts: usize,
    pub firsts: [Link; BLOCKS],
}

impl Splits {
    pub fn clear(&mut self, nblocks: usize, nvregs: u32)
        requires { (nblocks ≤ BLOCKS) × (nvregs ≤ MAX_VREGS) }
    {
        self.npins = 0;
        self.nshifts = 0;
        for b in 0..nblocks {
            self.firsts[b] = Link::End;
        }
        for id in 0..nvregs as usize {
            self.of[id] = WHOLE;
        }
    }

    /// A piece of a range, which lies in one block, takes at most a shift at each end.
    pub fn has_room(&self, pins: usize, pieces: usize) -> bool {
        self.npins <= PINS
            && pins <= PINS - self.npins
            && self.nshifts <= SHIFTS
            && pieces <= (SHIFTS - self.nshifts) / 2
    }

    /// Starts the bundle's split, with no region yet.
    pub fn begin(&mut self, b: VReg, bit: u32, writes_through: bool)
        requires { b.id < MAX_VREGS }
    {
        let first = (self.npins % PINS) as u32;
        self.of[b.id as usize] = Split {
            bit,
            writes_through,
            regions: Run { first, len: 0 },
        };
    }

    /// Adds a region to the split that was begun last.
    pub fn pin(&mut self, b: VReg, region: Region)
        requires { b.id < MAX_VREGS }
    {
        if self.npins < PINS {
            self.pins[self.npins] = region;
            self.npins += 1;
            let regions = &mut self.of[b.id as usize].regions;
            regions.len = regions.len.saturating_add(1);
        }
    }

    pub fn shift(&mut self, block: Label, bundle: VReg, when: When) {
        if self.nshifts < SHIFTS {
            let next = self.firsts[row(block)];
            self.shifts[self.nshifts] = Shift { bundle, when, next };
            self.firsts[row(block)] = Link::To {
                row: self.nshifts as u32,
            };
            self.nshifts += 1;
        }
    }

    pub fn first_shift(&self, block: Label) -> Link {
        self.firsts[row(block)]
    }

    pub fn shift_at(&self, row: u32) -> Shift {
        self.shifts[row as usize % SHIFTS]
    }

    pub fn of(&self, b: VReg) -> Split {
        self.of[b.id as usize % MAX_VREGS]
    }

    /// Whether the bundle is in its register in the region.
    pub fn holds(&self, b: VReg, region: Region) -> bool {
        let regions = self.of(b).regions;
        let mut low = regions.first as usize;
        let mut high = low + regions.len as usize;
        while low < high {
            let middle = (low + high) / 2;
            let pinned = self.pins[middle % PINS];
            if pinned.row == region.row {
                return true;
            }
            if pinned.row > region.row {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        false
    }
}
