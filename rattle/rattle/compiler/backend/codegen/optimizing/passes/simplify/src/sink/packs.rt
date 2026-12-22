// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lines of a block that do the same to neighboring words, as the fields of a point or the row of a
//! small matrix, come side by side as lines on lanes, where `mates` pairs them. `check` decides.

pub mod check;
pub mod counts;
mod fields;
pub mod handing;
pub mod late;
mod order;
mod rising;
mod search;
mod sums;

ghost { from Rattle.mid.specs.Grown use RowsGrew, Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::edit;
use crate::edit::Written;
use check::is_movable;
use crate::sink::copy_row;
use ids::{Label, Run};
use machine::{Float, Width};
use mid::{Func, INSTS, Inst, LaneOp, LaneSet, REGS};
use mid_func::build;
use mid_func::operand::reg;
use mid_func::regs::{Regs, reads, term_reads};
pub use search::may_pack;

/// The most lines that are ordered together.
pub const WINDOW: usize = 512;

/// The words of a register of 32 bytes.
const LANES: usize = 4;

const PACKS: usize = WINDOW / 2;

/// In no pack, or written by no line of the window.
const NONE: u16 = u16::MAX;

/// Lines that are to stand side by side, by their places in the window.
#[derive(Clone, Copy)]
pub struct Pack {
    pub lines: [u16; LANES],
    pub len: u8,
    /// The packs that give its operands.
    pub from: [u16; 2],
    /// What it costs to bring together operands that no pack gives.
    pub gathers: u32,
    /// The first pack of those that stand or fall together.
    pub group: u16,
    pub is_dropped: bool,
}

#[derive(Drop)]
pub struct Tables {
    /// How many operands name the register, up to 255.
    pub uses: [u8; REGS],
    /// The row that writes the register.
    pub home: [u32; REGS],
    /// The lines of the window, whose first row is `first`.
    pub first: u32,
    pub len: usize,
    pub pack_of: [u16; WINDOW],
    /// How many operands of packs name what the line writes.
    pub packed_uses: [u8; WINDOW],
    pub packs: [Pack; PACKS],
    pub npacks: usize,
    pub order: order::Tables,
    pub from: check::From,
    pub taken: check::Taken,
}

/// The operation on doubles as a line on lanes.
pub fn on_lanes(inst: Inst) -> Inst {
    match inst {
        Inst::FloatBin {
            op,
            f: Float::F64,
            dst,
            lhs,
            rhs,
        } => Inst::Lanes {
            op: LaneOp::Float { op },
            w: Width::W64,
            dst,
            lhs: reg(lhs),
            rhs: reg(rhs),
        },
        _ => inst,
    }
}

impl Tables {
    fn line(&self, f: &Func, at: usize) -> Inst {
        f.insts[(self.first as usize).saturating_add(at) % INSTS]
    }

    fn note_uses(&mut self, list: &Regs)
        requires { Room_ list.now }
    {
        for k in 0..list.len {
            let id = list.regs[k].id as usize % REGS;
            self.uses[id] = self.uses[id].saturating_add(1);
        }
    }

    fn survey_rows(&mut self, f: &Func, rows: Run, list: &mut Regs)
        requires { Good f.now × Within_ rows f.now.ninsts × Room_ list.old }
        ensures { Room_ list.new }
    {
        for row in rows.first..rows.first + rows.len {
            let inst = &f.insts[row as usize];
            reads(f, inst, list);
            self.note_uses(list);
            if let Written::One { dst } = edit::written_by(inst) {
                self.home[dst.id as usize % REGS] = row;
            }
        }
    }

    fn survey(&mut self, f: &Func)
        requires { Good f.now }
    {
        let mut list = Regs::new();
        for r in 0..f.nregs {
            self.uses[r] = 0;
            self.home[r] = u32::MAX;
        }
        for b in 0..f.nblocks {
            self.survey_rows(f, f.blocks[b].insts, &mut list);
            term_reads(f, &f.blocks[b].term, &mut list);
            self.note_uses(&list);
        }
    }

    /// Copies the rows as they stand, each `Nop` too.
    fn copy_rows(&mut self, f: &Func, out: &mut Func, rows: Run)
        requires { Good f.now × Sized out.old × Within_ rows f.now.ninsts }
        ensures { Sized out.new × RowsGrew out.old out.new }
    {
        for row in rows.first..rows.first + rows.len {
            self.from[out.ninsts % INSTS] = row;
            copy_row(f, out, row);
        }
    }

    /// Finds packs and an order for them. With `slow`, slow lines and loads start packs too.
    fn plan(&mut self, f: &Func, set: &LaneSet, slow: bool) -> bool
        requires { Good f.now }
    {
        let stored = self.find(f, set);
        let others = slow && self.find_slow(f, set);
        let risen = slow && self.find_risen(f, set);
        (stored || others || risen) && self.arrange(f)
    }

    /// Writes the rows, in a new order if packs pay. Returns whether they do.
    fn write_window(&mut self, f: &Func, out: &mut Func, set: &LaneSet, rows: Run) -> bool
        requires { Good f.now × Sized out.old × Within_ rows f.now.ninsts }
        ensures { Sized out.new × RowsGrew out.old out.new }
    {
        self.first = rows.first;
        self.len = rows.len as usize;
        if !self.plan(f, set, true) && !self.plan(f, set, false) {
            self.copy_rows(f, out, rows);
            return false;
        }
        for k in 0..self.len {
            let at = self.order.placed(k);
            let inst = self.line(f, at as usize);
            self.from[out.ninsts % INSTS] = rows.first.saturating_add(at as u32);
            let is_packed = self.pack_of[at as usize % WINDOW] != NONE;
            build::push(out, if is_packed { on_lanes(inst) } else { inst });
        }
        true
    }

    fn write_rows(&mut self, f: &Func, out: &mut Func, set: &LaneSet, insts: Run) -> bool
        requires { Good f.now × Sized out.old × Within_ insts f.now.ninsts }
        ensures { Sized out.new × RowsGrew out.old out.new }
    {
        let end = insts.first + insts.len;
        let mut first = insts.first;
        let mut any = false;
        while first < end {
            let len = movable_rows(f, first, end);
            if len == 0 {
                self.copy_rows(f, out, Run { first, len: 1 });
                first += 1;
            } else {
                any |= self.write_window(f, out, set, Run { first, len });
                first += len;
            }
        }
        any
    }

    fn write_block(&mut self, f: &Func, out: &mut Func, set: &LaneSet, b: Label) -> bool
        requires { Good f.now × Sized out.old × (b.id < f.now.nblocks) }
        ensures { Sized out.new }
    {
        build::start(out, b);
        let any = self.write_rows(f, out, set, f.blocks[b.id as usize].insts);
        let term = edit::copy_term(f, out, f.blocks[b.id as usize].term);
        build::end(out, b, term);
        any
    }
}

/// How many rows from `first` on may change places, up to a window.
fn movable_rows(f: &Func, first: u32, end: u32) -> u32
    requires { Good f.now × (first ≤ end) × (end ≤ f.now.ninsts) }
    ensures { first + result ≤ end }
{
    for row in first..end {
        if !is_movable(&f.insts[row as usize]) || (row - first) as usize == WINDOW {
            return row - first;
        }
    }
    end - first
}

/// Writes the result to `spare`, and returns whether lines were packed.
pub fn pack(f: &Func, spare: &mut Func, set: &LaneSet, t: &mut Tables) -> bool
    requires { Good f.now × Sized spare.old }
    ensures { Sized spare.new }
{
    if !search::may_pack(f) {
        return false;
    }
    t.survey(f);
    edit::begin(f, spare);
    edit::name_blocks(f, spare);
    let mut any = false;
    for b in 0..f.nblocks {
        any |= t.write_block(f, spare, set, Label { id: b as u32 });
    }
    any
}
