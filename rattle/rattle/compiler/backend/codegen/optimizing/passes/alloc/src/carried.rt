// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The reloads that a block finds in registers when it starts.

ghost { from Rattle.register_alloc.specs.Input use Numbered, edges_to };
ghost { from Rattle.register_alloc.specs.Live use Outline };
ghost { from Rattle.register_alloc.specs.TheConstants use order-EDGES as EDGES };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };

use crate::order::{Link, Order};
use crate::vregs::VReg;
use wide_low::BLOCKS;

/// Each register in `regs` holds the value of the spilled bundle in its row of `holds`.
#[derive(Clone, Copy)]
pub struct Cache {
    pub regs: u64,
    pub holds: [VReg; 64],
}

impl Cache {
    pub fn new() -> Cache {
        Cache {
            regs: 0,
            holds: [VReg { id: 0 }; 64],
        }
    }

    /// Keeps the registers that hold the same bundle in `other`.
    fn meet(&mut self, other: &Cache) {
        self.regs &= other.regs;
        let mut rest = self.regs;
        while rest != 0 {
            let bit = u64::trailing_zeros(rest);
            rest &= rest - 1;
            if bit < 64 && self.holds[bit as usize].id != other.holds[bit as usize].id {
                self.regs &= !(1 << bit);
            }
        }
    }
}

/// What each block that is rewritten leaves.
#[derive(Drop)]
pub struct Carried {
    pub left: [Cache; BLOCKS],
}

impl Carried {
    /// Records what the block leaves.
    pub fn leave(&mut self, b: usize, cache: &Cache)
        requires { b < BLOCKS }
    {
        self.left[b] = *cache;
    }

    /// What all the edges into the block bring: nothing, if any edge comes from a block that is not
    /// rewritten yet.
    pub fn at_start(&self, order: &Order, b: usize) -> Cache
        requires {
            (f : Outline) × ((f.nblocks ≤ BLOCKS) × (edges_to f f.nblocks ≤ EDGES))
            × Numbered f order.now
            × (b < f.nblocks)
        }
    {
        let mut at = order.preds[b];
        let mut cache = Cache::new();
        let mut is_first = true;
        while let Link::To { row } = at {
            let edge = order.edges[row as usize];
            at = edge.next;
            if edge.from as usize >= b {
                return Cache::new();
            }
            if is_first {
                cache = self.left[edge.from as usize];
            } else {
                cache.meet(&self.left[edge.from as usize]);
            }
            is_first = false;
        }
        cache
    }
}
