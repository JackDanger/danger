// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The blocks in which each bundle is read or written.

ghost { from Rattle.register_alloc.specs.Input use Calls, Numbered, Shaped };
ghost { from Rattle.register_alloc.specs.Ranges use Ranged };
ghost { from Rattle.register_alloc.specs.TheConstants use vregs-MAX_VREGS as MAX_VREGS };

use crate::names::Names;
use crate::order::{Link, Order};
use crate::vregs::{Kind, MAX_VREGS, VReg, VRegs};
use ids::{Label, Signatures};
use low_func::regs::Locs;
use low_func::target::{FuncOf, Machine};
use low_func::{regs, rows};
use wide_low::Inst;

/// One row for a bundle and a block that accesses it. A full table stops all splits.
pub const ACCESSES: usize = wide_limits::INSTRUCTIONS;

/// What one block does to a bundle.
#[derive(Clone, Copy)]
pub struct Access {
    pub block: Label,
    pub reads: bool,
    pub writes: bool,
    /// Some write is code, which a havoc is not.
    pub computes: bool,
    pub earlier: Link,
}

#[derive(Drop)]
pub struct Accesses {
    pub rows: [Access; ACCESSES],
    pub len: usize,
    pub lasts: [Link; MAX_VREGS],
    pub full: bool,
}

impl Accesses {
    pub fn last(&self, b: VReg) -> Link
        requires { b.id < MAX_VREGS }
    {
        self.lasts[b.id as usize]
    }

    pub fn at(&self, row: u32) -> Access {
        self.rows[row as usize % ACCESSES]
    }

    fn note(&mut self, b: VReg, block: Label, writes: bool, computes: bool)
        requires { b.id < MAX_VREGS }
    {
        let earlier = self.lasts[b.id as usize];
        if let Link::To { row } = earlier {
            let last = &mut self.rows[row as usize % ACCESSES];
            if last.block.id == block.id {
                last.reads |= !writes;
                last.writes |= writes;
                last.computes |= computes;
                return;
            }
        }
        if self.len >= ACCESSES {
            self.full = true;
            return;
        }
        self.rows[self.len] = Access {
            block,
            reads: !writes,
            writes,
            computes,
            earlier,
        };
        self.lasts[b.id as usize] = Link::To {
            row: self.len as u32,
        };
        self.len += 1;
    }

    fn note_all(&mut self, vs: &VRegs, locs: &Locs, block: Label)
        requires { Ranged vs.now × (locs.now.len ≤ 272) }
    {
        for k in 0..locs.len {
            if let Kind::Virtual { vreg } = vs.bundle_of(locs.locs[k]) {
                self.note(vreg, block, false, false);
            }
        }
    }

    /// A move within a bundle is no code.
    fn inst<O>(&mut self, vs: &VRegs, names: &Names, inst: &Inst<O>, nth: u32, block: Label)
        requires { Ranged vs.now }
    {
        if let Inst::Move { dst, src } = *inst {
            if vs.are_bundled(dst, src) {
                return;
            }
        }
        let (span, is_code) = (names.span(nth), !matches!(inst, Inst::Havoc { .. }));
        for k in 0..span.all() {
            let vreg = names.at(span, k);
            if vreg.id < vs.count {
                let writes = k >= span.reads as u32;
                self.note(vs.bundle(vreg), block, writes, writes && is_code);
            }
        }
    }

    pub fn fill<M: Machine>(
        &mut self,
        f: &FuncOf<M>,
        sigs: &Signatures,
        order: &Order,
        vs: &VRegs,
        names: &Names,
    )
        requires { Shaped f.now × Calls sigs.now f.now × Numbered f.now order.now × Ranged vs.now }
    {
        self.len = 0;
        self.full = false;
        for id in 0..vs.count as usize {
            self.lasts[id] = Link::End;
        }
        let mut locs = Locs::new();
        for b in 0..f.nblocks {
            let block = rows::block(f, b);
            let label = Label { id: b as u32 };
            for k in 0..block.insts.len {
                if !order.dead[(order.starts[b] + k) as usize] {
                    let nth = block.insts.first + k;
                    self.inst(vs, names, rows::inst(f, nth as usize), nth, label);
                }
            }
            regs::term_reads::<M>(sigs, f, &block.term, &mut locs);
            self.note_all(vs, &locs, label);
        }
    }
}
