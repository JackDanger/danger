// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The registers that a bundle is moved to or from, weighed by how often the moves run.

ghost { from Rattle.register_alloc.specs.Input use Shaped };
ghost { from Rattle.register_alloc.specs.Ranges use Ranged };
ghost { from Rattle.register_alloc.specs.TheConstants use vregs-MAX_VREGS as MAX_VREGS };

use crate::regions::Regions;
use crate::vregs::{Kind, MAX_VREGS, VReg, VRegs};
use ids::Label;
use low_func::rows;
use wide_low::{Func, Inst, Loc};

/// What a bundle asks for, whether or not it can have it for its whole length.
#[derive(Clone, Copy)]
pub struct Wish {
    pub all: u64,
    /// The register whose moves run most often, as a set of one, and how often they run.
    pub favorite: u64,
    pub frequency: u64,
}

const NO_WISH: Wish = Wish {
    all: 0,
    favorite: 0,
    frequency: 0,
};

impl Wish {
    fn add(&mut self, set: u64, frequency: u64) {
        self.all |= set;
        if set == self.favorite {
            self.frequency = self.frequency.saturating_add(frequency);
        } else if frequency > self.frequency {
            self.favorite = set;
            self.frequency = frequency;
        }
    }

    /// The favorite if it is among the registers, and else all of them.
    pub fn best_of(self, registers: u64) -> u64 {
        if registers & self.favorite != 0 {
            self.favorite
        } else {
            registers
        }
    }
}

#[derive(Drop)]
pub struct Wishes {
    pub rows: [Wish; MAX_VREGS],
}

impl Wishes {
    pub fn of(&self, b: VReg) -> Wish
        requires { b.id < MAX_VREGS }
    {
        self.rows[b.id as usize]
    }

    /// For one side of a move, whose other side is `other`.
    fn add(&mut self, vs: &VRegs, side: Loc, other: Loc, frequency: u64)
        requires { Ranged vs.now }
    {
        if let Kind::Physical { bit } = vs.kind_of(other) {
            if let Kind::Virtual { vreg } = vs.bundle_of(side) {
                self.rows[vreg.id as usize].add(1 << bit, frequency);
            }
        }
    }

    fn add_block<O, C>(&mut self, f: &Func<O, C>, vs: &VRegs, b: usize, frequency: u64)
        requires { Shaped f.now × Ranged vs.now × (b < f.now.nblocks) }
    {
        let insts = rows::block(f, b).insts;
        for k in insts.first..insts.first + insts.len {
            if let Inst::Move { dst, src } = *rows::inst(f, k as usize) {
                self.add(vs, dst, src, frequency);
                self.add(vs, src, dst, frequency);
            }
        }
    }

    pub fn fill<O, C>(&mut self, f: &Func<O, C>, regions: &Regions, vs: &VRegs)
        requires { Shaped f.now × Ranged vs.now }
    {
        for id in 0..vs.count as usize {
            self.rows[id] = NO_WISH;
        }
        for b in 0..f.nblocks {
            let frequency = regions.place(Label { id: b as u32 }).frequency;
            self.add_block(f, vs, b, frequency);
        }
    }
}
