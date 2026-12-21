// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The virtual registers that each instruction names, listed once for all the walks that read them.

ghost { from Rattle.low_func.specs.Named use CallFits };
ghost { from Rattle.register_alloc.specs.Input use Calls, Shaped };
ghost { from Rattle.register_alloc.specs.TheConstants use vregs-MAX_VREGS as MAX_VREGS };

use crate::vregs::{Kind, VReg, VRegs};
use ids::Signatures;
use low_func::regs::Locs;
use low_func::target::{FuncOf, Machine};
use low_func::{regs, rows};
use wide_low::{INSTS, Inst, Loc};

/// An operation reads at most four registers and writes at most three.
const ALL_NAMES: usize = 8 * INSTS;

/// A run of the table, with what the instruction reads before what it writes.
#[derive(Clone, Copy)]
pub struct Span {
    pub first: u32,
    pub reads: u8,
    pub writes: u8,
    /// It names a register of the processor. A call names no other.
    pub is_fixed: bool,
}

const UNNAMED: Span = Span {
    first: 0,
    reads: 0,
    writes: 0,
    is_fixed: false,
};

#[derive(Drop)]
pub struct Names {
    pub spans: [Span; INSTS],
    pub rows: [VReg; ALL_NAMES],
    pub len: usize,
    /// The table had no room for a register.
    pub full: bool,
}

impl Span {
    /// How many registers the instruction names.
    pub fn all(self) -> u32
        ensures { result ≤ 510 }
    {
        self.reads as u32 + self.writes as u32
    }
}

impl Names {
    /// What the function's nth instruction names.
    pub fn span(&self, nth: u32) -> Span {
        self.spans[nth as usize % INSTS]
    }

    /// The nth register of the run. Callers test that its id is below the count, or index modulo
    /// the table, so that nothing has to be proved of the table.
    pub fn at(&self, span: Span, nth: u32) -> VReg {
        self.rows[(span.first as usize + nth as usize) % ALL_NAMES]
    }

    fn put(&mut self, v: VReg) {
        if self.len < ALL_NAMES {
            self.rows[self.len] = v;
            self.len += 1;
        } else {
            self.full = true;
        }
    }

    fn note(&mut self, vs: &VRegs, loc: Loc, span: &mut Span) -> u8
        requires {
            (vs.now.gprs ≤ vs.now.count) × (vs.now.count ≤ MAX_VREGS) × (vs.now.files.first ≤ 32)
        }
        ensures { result ≤ 1 }
    {
        match vs.kind_of(loc) {
            Kind::Virtual { vreg } => {
                self.put(vreg);
                1
            }
            Kind::Physical { .. } => {
                span.is_fixed = true;
                0
            }
            Kind::Stack => 0,
        }
    }

    fn note_all(&mut self, vs: &VRegs, locs: &Locs, span: &mut Span) -> u8
        requires {
            (vs.now.gprs ≤ vs.now.count)
            × (vs.now.count ≤ MAX_VREGS)
            × (vs.now.files.first ≤ 32)
            × (locs.now.len ≤ 272)
        }
    {
        let mut count = 0u8;
        for k in 0..locs.len {
            count = count.wrapping_add(self.note(vs, locs.locs[k], span));
        }
        count
    }

    fn inst<M: Machine>(
        &mut self,
        sigs: &Signatures,
        vs: &VRegs,
        inst: &Inst<M::Op>,
        locs: &mut Locs,
    ) -> Span
        requires {
            (vs.now.gprs ≤ vs.now.count)
            × (vs.now.count ≤ MAX_VREGS)
            × (vs.now.files.first ≤ 32)
            × CallFits sigs.now inst.now
        }
    {
        let mut span = UNNAMED;
        span.first = (self.len % ALL_NAMES) as u32;
        match *inst {
            Inst::Nop => {}
            Inst::Call { .. } => span.is_fixed = true,
            Inst::Move { dst, src } => {
                span.reads = self.note(vs, src, &mut span);
                span.writes = self.note(vs, dst, &mut span);
            }
            Inst::Op { .. } | Inst::Havoc { .. } | Inst::Address { .. } => {
                regs::reads::<M>(sigs, inst, locs);
                span.reads = self.note_all(vs, locs, &mut span);
                regs::writes::<M>(sigs, inst, locs);
                span.writes = self.note_all(vs, locs, &mut span);
            }
        }
        span
    }

    pub fn fill<M: Machine>(&mut self, f: &FuncOf<M>, sigs: &Signatures, vs: &VRegs)
        requires {
            Shaped f.now
            × Calls sigs.now f.now
            × (vs.now.gprs ≤ vs.now.count)
            × (vs.now.count ≤ MAX_VREGS)
            × (vs.now.files.first ≤ 32)
        }
    {
        self.len = 0;
        self.full = false;
        let mut locs = Locs::new();
        for k in 0..f.ninsts {
            self.spans[k] = self.inst::<M>(sigs, vs, rows::inst(f, k), &mut locs);
        }
    }
}
