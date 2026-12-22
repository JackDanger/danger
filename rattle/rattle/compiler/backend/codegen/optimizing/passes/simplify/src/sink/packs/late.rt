// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Stores wait below the lines that are apart from them, so that narrow neighbors come together,
//! and the loads of an item come before its stores.

ghost { from Rattle.mid.specs.Grown use RowsGrew, Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::blocks::row_in;
use crate::edit;
use crate::sink::packs::check::are_apart;
use crate::sink::packs::{Tables, WINDOW};
use ids::{Label, Run};
use machine::{Float, Width};
use mid::{BLOCKS, FloatOp, Func, INSTS, Inst, Operand, Reg, Term};
use mid_func::build;
use mid_func::operand::{same_addr, same_start};
use mid_func::regs::Regs;

/// The most stores that wait together.
const MOST: usize = 32;

/// The rows of the lines that wait, oldest first.
#[derive(Drop)]
struct Waiting {
    rows: [u32; MOST],
    len: usize,
}

fn is_narrow_store(inst: Inst) -> bool {
    match inst {
        Inst::Store {
            w,
            src: Operand::Reg { .. },
            ..
        } => w != Width::W64,
        _ => false,
    }
}

/// The last few rows before this one.
fn rows_before(insts: Run, row: u32) -> Run {
    let first = row.saturating_sub(MOST as u32).max(insts.first);
    let len = row.saturating_sub(first);
    Run { first, len }
}

/// The next few rows after this one.
fn rows_after(insts: Run, row: u32) -> Run {
    let first = row.saturating_add(1);
    let left = insts.first.saturating_add(insts.len).saturating_sub(first);
    let len = left.min(MOST as u32);
    Run { first, len }
}

/// Whether the line stores where a row has loaded.
fn stores_back(f: &Func, rows: Run, inst: Inst) -> bool {
    let Inst::Store { addr: to, .. } = inst else {
        return false;
    };
    let lines = f.insts.iter().skip(rows.first as usize);
    lines.take(rows.len as usize).any(
        |line| matches!(*line, Inst::Load { addr, .. } if same_addr(addr, to)),
    )
}

/// Whether a row goes on from the float.
fn goes_on_from(f: &Func, rows: Run, x: Reg) -> bool {
    let lines = f.insts.iter().skip(rows.first as usize);
    lines.take(rows.len as usize).any(
        |line| matches!(*line, Inst::FloatBin { lhs, .. } if lhs.id == x.id),
    )
}

/// Whether a row loads or computes the float.
fn is_worked_out(f: &Func, rows: Run, x: Reg) -> bool {
    let lines = f.insts.iter().skip(rows.first as usize);
    lines.take(rows.len as usize).any(
        |line| matches!(*line, Inst::Load { dst, .. } | Inst::FloatBin { dst, .. } if dst.id == x.id),
    )
}

/// The most lines of a turn that is looked at.
const MAX_TURN: u32 = 48;

/// Whether the load takes another field of the item that the store writes.
fn is_other_field(store: Inst, load: Inst) -> bool {
    match (store, load) {
        (Inst::Store { w, addr, .. }, Inst::Load { w: x, addr: at, .. }) => {
            w == x && same_start(addr, at) && addr.disp != at.disp
        }
        _ => false,
    }
}

/// Whether the block is a short loop that loads a field after it has stored another, which keeps
/// `vector` from it.
fn loads_late(f: &Func, b: usize) -> bool {
    let block = f.blocks[b % BLOCKS];
    let Term::Branch { yes, no, .. } = block.term else {
        return false;
    };
    let insts = block.insts;
    if (yes.id as usize != b && no.id as usize != b) || insts.len > MAX_TURN {
        return false;
    }
    let is_late = |k: u32| (0..k).any(|at| is_other_field(
        row_in(f, insts, at),
        row_in(f, insts, k),
    ));
    (0..insts.len).any(is_late)
}

pub fn some_load_late(f: &Func) -> bool {
    (0..f.nblocks).any(|b| loads_late(f, b))
}

fn has(lines: u64, k: u32) -> bool {
    lines >> (k % 64) & 1 == 1
}

/// Whether line `later` is apart from those from `k` on that are still to be written.
fn may_rise(f: &Func, insts: Run, k: u32, later: u32, written: u64, list: &mut Regs) -> bool
    requires { Good f.now × Room_ list.old }
    ensures { Room_ list.new }
{
    let at = (insts.first as usize + later as usize) % INSTS;
    for other in k..later {
        let row = (insts.first as usize + other as usize) % INSTS;
        if !has(written, other) && !are_apart(f, &f.insts[row], &f.insts[at], list) {
            return false;
        }
    }
    true
}

/// The stores that wait.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Late {
    Narrow,
    /// Those that update a word in place too.
    Updates,
    /// Those of loops that load a field after they have stored another wait for such loads.
    Fields,
}

impl Waiting {
    /// Whether the line starts a chain of sums from an `f32` of before the block, or goes on with the
    /// one that waits. What it adds can then share words.
    fn is_summed(&self, f: &Func, insts: Run, row: u32, inst: Inst) -> bool {
        let Inst::FloatBin {
            op: FloatOp::Add,
            f: Float::F32,
            dst,
            lhs,
            ..
        } = inst
        else {
            return false;
        };
        let Some(&last) = self.rows.get(self.len.wrapping_sub(1)) else {
            return !is_worked_out(f, rows_before(insts, row), lhs)
                && goes_on_from(f, rows_after(insts, row), dst);
        };
        matches!(f.insts.get(last as usize), Some(Inst::FloatBin { dst, .. }) if dst.id == lhs.id)
    }

    fn may_pass(&self, f: &Func, row: u32, list: &mut Regs) -> bool
        requires { Good f.now × Room_ list.old }
        ensures { Room_ list.new }
    {
        let inst = f.insts[row as usize % INSTS];
        for k in 0..self.len {
            let store = self.rows[k % MOST];
            let is_near = (row.saturating_sub(store) as usize) < WINDOW / 2;
            if !is_near || !are_apart(f, &f.insts[store as usize % INSTS], &inst, list) {
                return false;
            }
        }
        true
    }
}

impl Tables {
    pub fn write_one(&mut self, out: &mut Func, f: &Func, row: u32)
        requires { Sized out.old }
        ensures { Sized out.new × RowsGrew out.old out.new }
    {
        self.from[out.ninsts % INSTS] = row;
        build::push(out, f.insts[row as usize % INSTS]);
    }

    fn flush(&mut self, out: &mut Func, f: &Func, waiting: &mut Waiting)
        requires { Sized out.old }
        ensures { Sized out.new × RowsGrew out.old out.new }
    {
        for k in 0..waiting.len {
            self.write_one(out, f, waiting.rows[k % MOST]);
        }
        waiting.len = 0;
    }

    /// Returns whether a line moved.
    fn delay_rows(
        &mut self,
        f: &Func,
        out: &mut Func,
        insts: Run,
        late: Late,
        list: &mut Regs,
    ) -> bool
        requires { Good f.now × Sized out.old × Within_ insts f.now.ninsts × Room_ list.old }
        ensures { Sized out.new × RowsGrew out.old out.new × Room_ list.new }
    {
        let mut waiting = Waiting {
            rows: [0; MOST],
            len: 0,
        };
        let mut any = false;
        for row in insts.first..insts.first + insts.len {
            let inst = f.insts[row as usize];
            let goes_on = waiting.is_summed(f, insts, row, inst);
            let is_store = goes_on | matches!(inst, Inst::Store { .. });
            if waiting.len >= MOST || (!is_store && !waiting.may_pass(f, row, list)) {
                self.flush(out, f, &mut waiting);
            }
            let updates = late == Late::Updates && stores_back(f, rows_before(insts, row), inst);
            if goes_on | updates | is_narrow_store(inst) | (is_store & (waiting.len > 0)) {
                waiting.rows[waiting.len % MOST] = row;
                waiting.len = waiting.len.saturating_add(1);
            } else {
                any |= waiting.len > 0;
                self.copy_rows(f, out, Run { first: row, len: 1 });
            }
        }
        self.flush(out, f, &mut waiting);
        any
    }

    /// Writes the loads of other fields that may pass the store in line `k`, and adds them to the
    /// lines that are `written`.
    fn raise_above(
        &mut self,
        f: &Func,
        out: &mut Func,
        insts: Run,
        k: u32,
        written: u64,
        list: &mut Regs,
    ) -> u64
        requires { Good f.now × Sized out.old × Room_ list.old }
        ensures { Sized out.new × RowsGrew out.old out.new × Room_ list.new }
    {
        let mut all = written;
        let store = row_in(f, insts, k);
        for later in k.saturating_add(1)..insts.len {
            if is_other_field(store, row_in(f, insts, later))
                && !has(all, later)
                && may_rise(f, insts, k, later, all, list)
            {
                self.write_one(out, f, insts.first.saturating_add(later));
                all |= 1 << (later % 64);
            }
        }
        all
    }

    /// Returns whether a line moved.
    fn raise_loads(&mut self, f: &Func, out: &mut Func, insts: Run, list: &mut Regs) -> bool
        requires { Good f.now × Sized out.old × Within_ insts f.now.ninsts × Room_ list.old }
        ensures { Sized out.new × RowsGrew out.old out.new × Room_ list.new }
    {
        let mut written = 0;
        for k in 0..insts.len {
            if !has(written, k) {
                written = self.raise_above(f, out, insts, k, written, list);
                let first = insts.first + k;
                self.copy_rows(f, out, Run { first, len: 1 });
            }
        }
        written != 0
    }
}

impl Tables {
    fn order_rows(
        &mut self,
        f: &Func,
        out: &mut Func,
        b: usize,
        late: Late,
        list: &mut Regs,
    ) -> bool
        requires { Good f.now × Sized out.old × (b < f.now.nblocks) × Room_ list.old }
        ensures { Sized out.new × RowsGrew out.old out.new × Room_ list.new }
    {
        let insts = f.blocks[b].insts;
        match late {
            Late::Narrow | Late::Updates => self.delay_rows(f, out, insts, late, list),
            Late::Fields if loads_late(f, b) => self.raise_loads(f, out, insts, list),
            Late::Fields => {
                self.copy_rows(f, out, insts);
                false
            }
        }
    }
}

/// Writes the result to `spare`, and returns whether lines moved.
pub fn delay_stores(f: &Func, spare: &mut Func, t: &mut Tables, late: Late) -> bool
    requires { Good f.now × Sized spare.old }
    ensures { Sized spare.new }
{
    let mut list = Regs::new();
    edit::begin(f, spare);
    edit::name_blocks(f, spare);
    let mut any = false;
    for b in 0..f.nblocks {
        let label = Label { id: b as u32 };
        build::start(spare, label);
        any |= t.order_rows(f, spare, b, late, &mut list);
        let term = edit::copy_term(f, spare, f.blocks[b].term);
        build::end(spare, label, term);
    }
    any
}
