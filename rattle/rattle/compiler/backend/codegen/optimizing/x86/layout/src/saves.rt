// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The cells that hold the caller's registers go to the top of the frame, their stores to the start
//! of a block and their loads to the end of one that returns, so that emission can push and pop.
//! `check_alloc` runs after this search.

ghost { from Rattle.wide_low.specs.Grown use Sized };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS, INSTS };

use crate::frame::Fitted;
use crate::{apart, frame, shape};
use ids::Signatures;
use low_func::regs::Locs;
use low_func::rename::Renaming;
use low_func::target::{Fold, Machine};
use machine::Reg;
use support::run;
use wide_low::{INSTS, Loc};
use wide_x64_low::{FIRST_VIRTUAL, Func, Inst, Term};
use x64_machine::X64;

const MOST: usize = 8;

/// How many lines a store or load may pass.
const FARTHEST: usize = 32;

/// The register's value at the entry goes to the cell.
#[derive(Clone, Copy)]
struct Save {
    reg: u32,
    cell: u32,
}

/// The first goes highest.
#[derive(Clone, Copy)]
pub struct Saves {
    rows: [Save; MOST],
    len: usize,
}

fn bit(loc: Loc) -> u32 {
    match loc {
        Loc::Gpr { reg } if reg.n < 32 => 1 << reg.n,
        _ => 0,
    }
}

fn bits(named: &Locs) -> u32 {
    let mut set = 0;
    for k in 0..named.len.min(named.locs.len()) {
        set |= bit(named.locs[k]);
    }
    set
}

/// A call writes none of the registers that are saved.
fn written(inst: Inst, named: &mut Locs) -> u32 {
    match inst {
        Inst::Move { dst, .. } | Inst::Havoc { dst } => bit(dst),
        Inst::Address { dst, .. } => bit(Loc::Gpr { reg: dst }),
        Inst::Op { op } => {
            named.len = 0;
            X64::writes(op, named);
            bits(named)
        }
        Inst::Nop | Inst::Call { .. } => 0,
    }
}

fn read(inst: Inst, named: &mut Locs) -> u32 {
    match inst {
        Inst::Move { src, .. } => bit(src),
        Inst::Op { op } => {
            named.len = 0;
            X64::reads(op, named);
            bits(named)
        }
        _ => 0,
    }
}

fn is_gpr(loc: Loc, n: u32) -> bool {
    matches!(loc, Loc::Gpr { reg } if reg.n == n)
}

fn moves(inst: Inst, to: u32, from: u32) -> bool {
    matches!(inst, Inst::Move { dst, src } if is_gpr(dst, to) && is_gpr(src, from))
}

fn names_cell(inst: Inst, cell: u32) -> bool {
    let [one, other] = apart::may_be_cells(inst);
    is_gpr(one, cell) || is_gpr(other, cell) || matches!(inst, Inst::Havoc { .. })
}

impl Saves {
    fn rank(&self, cell: u32) -> Option<u32> {
        for k in 0..self.len.min(MOST) {
            if self.rows[k].cell == cell {
                return Some(k as u32);
            }
        }
        None
    }

    /// A line saves a register if no earlier one has saved or written it.
    fn note(&mut self, inst: Inst, seen: u32) -> u32 {
        let Inst::Move {
            dst: Loc::Gpr { reg: to },
            src: Loc::Gpr { reg: from },
        } = inst
        else {
            return 0;
        };
        let own = bit(Loc::Gpr { reg: from });
        if to.n < FIRST_VIRTUAL || !X64::is_kept(from.n) || seen & own != 0 {
            return 0;
        }
        if self.len < MOST && self.rank(to.n).is_none() {
            self.rows[self.len] = Save {
                reg: from.n,
                cell: to.n,
            };
            self.len += 1;
        }
        own
    }

    fn find(f: &Func) -> Saves
        requires { Sized f.now }
    {
        let mut saves = Saves {
            rows: [Save { reg: 0, cell: 0 }; MOST],
            len: 0,
        };
        let (mut named, mut seen) = (Locs::new(), 0);
        for b in 0..f.nblocks {
            let rows = f.blocks[b].insts;
            if run::within(rows, INSTS) {
                for k in 0..rows.len {
                    let inst = f.insts[(rows.first + k) as usize];
                    seen |= saves.note(inst, seen) | written(inst, &mut named);
                }
            }
        }
        saves
    }

    /// The other cells close up below.
    fn moved(&self, loc: Loc, end: u32) -> Loc {
        let Loc::Gpr { reg } = loc else {
            return loc;
        };
        if let Some(rank) = self.rank(reg.n) {
            let n = end.saturating_sub(rank.saturating_add(1));
            return Loc::Gpr { reg: Reg { n } };
        }
        let mut n = reg.n;
        for k in 0..self.len.min(MOST) {
            if self.rows[k].cell < reg.n {
                n = n.saturating_sub(1);
            }
        }
        Loc::Gpr { reg: Reg { n } }
    }

    fn renamed(&self, inst: Inst, end: u32) -> Inst {
        match inst {
            Inst::Move { dst, src } => Inst::Move {
                dst: self.moved(dst, end),
                src: self.moved(src, end),
            },
            Inst::Havoc { dst } => Inst::Havoc {
                dst: self.moved(dst, end),
            },
            Inst::Op { op } => match X64::fold(op) {
                Fold::Read { loc } | Fold::Written { loc } => {
                    let mut names = Renaming::new();
                    names.add(loc, self.moved(loc, end));
                    Inst::Op {
                        op: X64::renamed(op, &names),
                    }
                }
                Fold::None => inst,
            },
            Inst::Nop | Inst::Call { .. } | Inst::Address { .. } => inst,
        }
    }
}

/// Numbers the cells again, and says which they are now.
pub fn raise(f: &mut Func, sigs: &Signatures) -> Saves
    requires { Sized f.old }
    ensures { Sized f.new }
{
    let mut saves = Saves::find(f);
    let found = saves.len.min(MOST);
    saves.len = 0;
    if found == 0 || f.nregs < FIRST_VIRTUAL || f.nxmms < FIRST_VIRTUAL {
        return saves;
    }
    if !shape::own_fits(f, sigs) {
        return saves;
    }
    let incoming = ids_func::stack_words(sigs, sigs.of[f.id.id as usize].params);
    let Fitted::Frame { frame } = frame::fit(f, incoming) else {
        return saves;
    };
    if frame.lowered {
        return saves;
    }

    saves.len = found;
    let end = FIRST_VIRTUAL + frame.top.saturating_sub(frame.cells) / 8;
    for k in 0..f.ninsts {
        f.insts[k] = saves.renamed(f.insts[k], end);
    }
    f.nregs = end;
    for k in 0..found {
        saves.rows[k].cell = end.saturating_sub(k as u32 + 1);
    }
    saves
}

/// The row of the store, if it may come first of the rows from `first` on.
fn store_from(f: &Func, save: Save, first: usize, end: usize, named: &mut Locs) -> Option<usize>
    requires { end ≤ INSTS }
{
    for row in first..end.min(first.saturating_add(FARTHEST)) {
        let inst = f.insts[row];
        if moves(inst, save.cell, save.reg) {
            return Some(row);
        }
        let is_written = written(inst, named) >> (save.reg % 32) & 1 != 0;
        if is_written || names_cell(inst, save.cell) || matches!(inst, Inst::Call { .. }) {
            return None;
        }
    }
    None
}

/// The row of the load, if it may come last of the rows before `end`.
fn load_before(f: &Func, save: Save, first: usize, end: usize, named: &mut Locs) -> Option<usize>
    requires { end ≤ INSTS }
{
    let mut row = end;
    while row > first.max(end.saturating_sub(FARTHEST)) {
        row -= 1;
        let inst = f.insts[row];
        if moves(inst, save.reg, save.cell) {
            return Some(row);
        }
        let is_named = (written(inst, named) | read(inst, named)) >> (save.reg % 32) & 1 != 0;
        if is_named || names_cell(inst, save.cell) || matches!(inst, Inst::Call { .. }) {
            return None;
        }
    }
    None
}

/// Moves a line, and those between by one row the other way.
fn carry(f: &mut Func, from: usize, to: usize)
    requires { Sized f.old }
    ensures { Sized f.new }
{
    if from >= INSTS || to >= INSTS {
        return;
    }
    let inst = f.insts[from];
    for row in from..to {
        f.insts[row] = f.insts[row + 1];
    }
    let mut row = from;
    while row > to {
        f.insts[row] = f.insts[row - 1];
        row -= 1;
    }
    f.insts[to] = inst;
}

impl Saves {
    fn stores_first(&self, f: &mut Func, first: usize, end: usize, named: &mut Locs)
        requires { Sized f.old × (end ≤ INSTS) }
        ensures { Sized f.new }
    {
        for k in 0..self.len.min(MOST) {
            let to = first.saturating_add(k);
            let Some(row) = store_from(f, self.rows[k], to, end, named) else {
                return;
            };
            carry(f, row, to);
        }
    }

    fn loads_last(&self, f: &mut Func, first: usize, end: usize, named: &mut Locs)
        requires { Sized f.old × (end ≤ INSTS) }
        ensures { Sized f.new }
    {
        for k in 0..self.len.min(MOST) {
            let before = end.saturating_sub(k);
            let Some(row) = load_before(f, self.rows[k], first, before, named) else {
                return;
            };
            carry(f, row, before.saturating_sub(1));
        }
    }

    fn gather_in(&self, f: &mut Func, b: usize, named: &mut Locs)
        requires { Sized f.old × (b < BLOCKS) }
        ensures { Sized f.new }
    {
        let block = f.blocks[b];
        if block.insts.len == 0 || !run::within(block.insts, INSTS) {
            return;
        }
        let first = block.insts.first as usize;
        let end = first + block.insts.len as usize;
        self.stores_first(f, first, end, named);
        if let Term::Ret = block.term {
            // The loads come before a call that takes the place of the return.
            let ends_in_call = matches!(f.insts[end - 1], Inst::Call { .. });
            self.loads_last(f, first, end - ends_in_call as usize, named);
        }
    }

    pub fn gather(&self, f: &mut Func)
        requires { Sized f.old }
        ensures { Sized f.new }
    {
        let mut named = Locs::new();
        let nblocks = f.nblocks;
        for b in 0..nblocks {
            self.gather_in(f, b, &mut named);
        }
    }
}
