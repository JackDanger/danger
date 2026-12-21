// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bundles that an operation names, and which of them can be a memory operand.

ghost { from Rattle.register_alloc.specs.Ranges use Listed, Ranged, RowAdded };

use crate::names::Names;
use crate::vregs::{Kind, VReg, VRegs};
use low_func::regs::Locs;
use low_func::rename::MAX_NAMES;
use low_func::target::Fold;
use machine::Reg;
use wide_low::Loc;

#[derive(Clone, Copy)]
pub struct Operand {
    pub bundle: VReg,
    pub reads: bool,
    pub writes: bool,
    /// A spill slot can take its place as a memory operand.
    pub folds: bool,
}

#[derive(Drop)]
pub struct Operands {
    pub rows: [Operand; MAX_NAMES],
    pub len: usize,
}

pub fn unused(bundle: VReg) -> Operand
    ensures { result.bundle.id ≡ bundle.id }
{
    Operand {
        bundle,
        reads: false,
        writes: false,
        folds: false,
    }
}

impl Operands {
    pub fn new() -> Operands {
        let rows = [unused(VReg { id: 0 }); MAX_NAMES];
        Operands { rows, len: 0 }
    }

    /// The bundle's row, or the number of rows if it has none.
    pub fn row_of(&self, bundle: VReg) -> usize
        requires { self.now.len ≤ 4 }
        ensures { result ≤ self.now.len }
    {
        let mut k = 0;
        while k < self.len && self.rows[k].bundle.id != bundle.id {
            k += 1;
        }
        k
    }

    /// The bundle's row, added if it has none. An operation names at most `MAX_NAMES` registers, so
    /// the table has room. If it had none, the last row is returned, and `check_alloc` decides.
    fn row(&mut self, bundle: VReg) -> usize
        requires { self.old.len ≤ 4 }
        ensures { RowAdded self.old self.new bundle result }
    {
        let k = self.row_of(bundle);
        if k == MAX_NAMES {
            return k - 1;
        }
        if k == self.len {
            self.rows[k] = unused(bundle);
            self.len += 1;
        }
        k
    }
}

fn folds(vs: &VRegs, fold: Fold, bundle: VReg) -> bool
    requires { Ranged vs.now }
{
    match fold {
        Fold::None => false,
        Fold::Read { loc } | Fold::Written { loc } => vs.is_in(loc, bundle),
    }
}

fn read_by(vs: &VRegs, vreg: VReg, fold: Fold, out: &mut Operands)
    requires { Ranged vs.now × (vreg.id < vs.now.count) × Listed vs.now.count out.old }
    ensures { Listed vs.now.count out.new }
{
    let at = out.row(vreg);
    let o = &mut out.rows[at];
    o.folds = !o.reads && folds(vs, fold, vreg);
    o.reads = true;
}

fn written_by(vs: &VRegs, vreg: VReg, fold: Fold, out: &mut Operands)
    requires { (vreg.id < vs.now.count) × Listed vs.now.count out.old }
    ensures { Listed vs.now.count out.new }
{
    let at = out.row(vreg);
    let o = &mut out.rows[at];
    o.folds = if let Fold::Written { .. } = fold {
        o.folds || !o.reads
    } else {
        false
    };
    o.writes = true;
}

pub fn of_address(vs: &VRegs, dst: Reg, out: &mut Operands)
    requires { Ranged vs.now }
    ensures { Listed vs.now.count out.new }
{
    out.len = 0;
    add_written(vs, dst, false, out);
}

/// Of the function's nth instruction. A bundle folds if the foldable operand is the only one that
/// names it.
pub fn of_op(vs: &VRegs, names: &Names, nth: u32, fold: Fold, out: &mut Operands)
    requires { Ranged vs.now }
    ensures { Listed vs.now.count out.new }
{
    out.len = 0;
    let span = names.span(nth);
    for k in 0..span.all() {
        let vreg = names.at(span, k);
        if vreg.id < vs.count {
            if k < span.reads as u32 {
                read_by(vs, vs.bundle(vreg), fold, out);
            } else {
                written_by(vs, vs.bundle(vreg), fold, out);
            }
        }
    }
}

fn add_written(vs: &VRegs, reg: Reg, reads: bool, out: &mut Operands)
    requires { Ranged vs.now × Listed vs.now.count out.old }
    ensures { Listed vs.now.count out.new }
{
    if let Kind::Virtual { vreg } = vs.bundle_of(Loc::Gpr { reg }) {
        let at = out.row(vreg);
        let o = &mut out.rows[at];
        o.reads = o.reads || reads;
        o.writes = true;
    }
}

/// A table's index counts as written, so that it shares no register with the temporaries.
pub fn of_table(vs: &VRegs, index: Reg, base: Reg, target: Reg, out: &mut Operands)
    requires { Ranged vs.now }
    ensures { Listed vs.now.count out.new }
{
    out.len = 0;
    add_written(vs, index, true, out);
    add_written(vs, base, false, out);
    add_written(vs, target, false, out);
}

/// The registers that a terminator other than a table reads.
pub fn of_branch(vs: &VRegs, locs: &Locs, out: &mut Operands)
    requires { Ranged vs.now × (locs.now.len ≤ 272) }
    ensures { Listed vs.now.count out.new }
{
    out.len = 0;
    for k in 0..locs.len {
        if let Kind::Virtual { vreg } = vs.bundle_of(locs.locs[k]) {
            read_by(vs, vreg, Fold::None, out);
        }
    }
}
