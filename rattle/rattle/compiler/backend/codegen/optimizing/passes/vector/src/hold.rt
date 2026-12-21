// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A copy of a counted loop that holds cells in registers. A cell is some bytes at one address in
//! all the turns. Tests at run time show that no other range meets a cell, where one of the two is
//! written. The copy loads its cells before its first turn, reads and writes their registers in its
//! turns, and stores them after its last. Its other rows stand as they are, and its test is the
//! loop's own.

mod budget;
pub mod scan;

ghost { from Rattle.expand_theory.specs.Running use Begun, Lines };
ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.mid.specs.Graph use plain };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Meaning use Regs };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost {
  from Rattle.vector.specs.Hold use
    Beside, CellSound, CellsSized, ClearTo, Cleared, FloatFits, GivesWithin, HasCell, LoadRow,
    Named, Needs, PairSound, Puts, RowOn, RowSound, Same, Sound, SparedBy, body_of, cell_addr,
    cell_of, cell_reg, held_of, is_stored, kept_of, line_for
};
ghost { from Rattle.vector.specs.Turns.Ranged use Tabled };
ghost { from Rattle.vector.specs.Turns.Roles use KeptAt };
ghost { from Rattle.vector.specs.Sizes use Near, RangesSized };
ghost { from Rattle.vector.specs.View use Found, InTable, len_of, loop_of };
ghost { from Rattle.vector.specs.Wide use Plain, Tried, Under };
ghost { from Rattle.vector_theory.specs.Guards use Guards };
ghost { from Rattle.vector_theory.specs.Held use Fits, loads_of, stores_of };
ghost { from std.List use map };

use crate::Tables;
use crate::ranges::{Range, Ranges, Touch, Trip, access, require};
use crate::turn::{ROWS, Turn};
use crate::wide::Try;
use crate::wide::apart::stay_apart;
use crate::wide::guards::{require_count, require_starts};
use budget::{MOST_LANES, MOST_STORED_LANES, REGISTER_WORDS, stored_words, takes_lanes};
use expand::emit::test;
use ids::{Class, Label};
use machine::{Float, Width};
use mid::{Addr, Base, Cond, Func, Index, Inst, Operand, Reg, Term, Test, ThreeOp};
use mid_func::build;
use mid_func::operand::{imm, reg};
use support::word;

/// The most cells that a loop has.
const CELLS: usize = 128;

/// A loop that needs more tests stays as it is.
const MAX_TESTS: u32 = 8;

/// A loop of fewer turns does not pay for its tests.
const LEAST_TURNS: u64 = 4;

/// A budget for cells in general registers, where a cell that is stored counts three, since it
/// costs a load and a store as well. It is a price and not a count of the machine's registers.
const MAX_WORDS: u32 = 18;

/// The bytes of one access in all the turns.
#[derive(Clone, Copy)]
pub struct Cell {
    range: usize,
    start: Reg,
    disp: i32,
    w: Width,
    class: Class,
    /// A row that loads the cell, and one that stores it.
    load: Option<usize>,
    store: Option<usize>,
    /// A store cuts the word to the cell's width by a line. Otherwise the word fits.
    cuts: bool,
}

#[derive(Drop)]
pub struct Cells {
    all: [Cell; CELLS],
    len: usize,
    /// The cell that each row touches, if it is held.
    of: [Option<usize>; ROWS],
    /// The register of the first cell. The others follow it.
    first: u32,
}

fn class_of(f: &Func, r: Reg) -> Option<Class>
    requires { Sized f.now }
{
    if r.id as usize >= f.nregs {
        return None;
    }
    Some(f.classes[r.id as usize])
}

/// The class of what the row loads or stores, if it is a register.
fn class_in(f: &Func, inst: Inst) -> Option<Class>
    requires { Sized f.now }
{
    match inst {
        Inst::Load { dst, .. } => class_of(f, dst),
        Inst::Store {
            src: Operand::Reg { reg },
            ..
        } => class_of(f, reg),
        _ => None,
    }
}

fn is_some(row: Option<usize>) -> bool
    ensures { result ≡ is_stored row }
{
    row.is_some()
}

/// Whether the bytes at two displacements of one start meet.
fn overlap(a: i32, a_w: Width, b: i32, b_w: Width) -> bool
    ensures { result ≡ false → Beside a a_w b b_w }
{
    (a as i64) < b as i64 + word::bytes(b_w) as i64
        && (b as i64) < a as i64 + word::bytes(a_w) as i64
}

fn float_fits(f: Float, w: Width) -> bool
    ensures { result ≡ true → FloatFits f w }
{
    match f {
        Float::F32 => w == Width::W32 || w == Width::W64,
        Float::F64 => w == Width::W64,
    }
}

/// Whether the line gives a word that fits the width.
fn gives_within(inst: Inst, w: Width) -> bool
    ensures { result ≡ true → GivesWithin inst w }
{
    match inst {
        Inst::Load { w: from, .. } => word::bytes(from) <= word::bytes(w),
        Inst::FloatBin { f, .. } | Inst::FloatNeg { f, .. } | Inst::IntToFloat { f, .. } => {
            float_fits(f, w)
        }
        Inst::FloatToFloat { to, .. } => float_fits(to, w),
        Inst::Three {
            op: ThreeOp::Fma { f },
            ..
        } => float_fits(f, w),
        _ => false,
    }
}

/// Whether the register, which the row stores, holds a word that fits the width.
fn fits_word(f: &Func, t: &Turn, row: usize, r: Reg, w: Width) -> bool
    requires { InTable f.now t.now × (row < len_of f.now t.now) }
    ensures { result ≡ true → Fits (loop_of f.now t.now) row r w }
{
    if w == Width::W64 {
        return true;
    }
    let Some(writer) = t.writer(f, r) else {
        return false;
    };
    writer < row && gives_within(t.row(f, writer), w)
}

/// The line that stands for the row of the cell whose register is `held`.
fn held_line(inst: Inst, c: Cell, held: Reg) -> Inst
    ensures { result ≡ held_of c held inst }
{
    match inst {
        Inst::Load { dst, .. } => Inst::Move {
            dst,
            src: reg(held),
        },
        Inst::Store {
            w,
            src: Operand::Imm { bits },
            ..
        } => Inst::Move {
            dst: held,
            src: imm(word::low(w, bits)),
        },
        Inst::Store {
            w,
            src: Operand::Reg { reg: from },
            ..
        } => {
            if c.cuts {
                Inst::Zext {
                    from: w,
                    dst: held,
                    src: from,
                }
            } else {
                Inst::Move {
                    dst: held,
                    src: reg(from),
                }
            }
        }
        _ => inst,
    }
}

/// Whether what the row stores can go to the cell's register.
fn puts(f: &Func, t: &Turn, row: usize, inst: Inst, c: Cell) -> bool
    requires { InTable f.now t.now × (row < len_of f.now t.now) }
    ensures { result ≡ true → Puts f.now t.now row inst c }
{
    if let Inst::Store {
        w,
        src: Operand::Reg { reg: r },
        ..
    } = inst
    {
        return c.cuts || fits_word(f, t, row, r, w);
    }
    true
}

/// Whether a test must keep the two ranges apart: one stays, and one is written.
fn needs_test(a: Range, b: Range) -> bool
    ensures { Needs a b → result ≡ true }
{
    (a.stride == 0 || b.stride == 0) && (a.stores || b.stores)
}

/// Whether at most `MAX_TESTS` pairs of ranges need a test.
fn few_tests(r: &Ranges) -> bool
    requires { RangesSized r.now }
{
    let mut left = MAX_TESTS;
    for k in 0..r.len {
        for n in 0..k {
            if needs_test(r.all[k], r.all[n]) {
                if left == 0 {
                    return false;
                }
                left -= 1;
            }
        }
    }
    true
}

/// Ends `block` with the test that the two ranges share no byte over all the turns, if they need
/// one, and returns the open block in which it holds.
fn require_pair(a: Range, b: Range, out: &mut Func, block: Label, trip: Trip, head: Label) -> Label
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (head.id < BLOCKS)
        × Near a
        × Near b
        × (Whole out.old → trip.all.id < out.old.nregs)
    }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Begun out.new result.id
        × Guards out.old out.new block.id result.id head.id
            (λ area ρ ρ'. Cleared trip out.old.nregs a b ρ)
    }
{
    if needs_test(a, b) {
        return stay_apart(out, block, a, b, trip, head);
    }
    block
}

/// The tests of all pairs of ranges.
fn require_clear(r: &Ranges, out: &mut Func, block: Label, trip: Trip, head: Label) -> Label
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (head.id < BLOCKS)
        × RangesSized r.now
        × (Whole out.old → trip.all.id < out.old.nregs)
    }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Begun out.new result.id
        × Guards out.old out.new block.id result.id head.id
            (λ area ρ ρ'. ClearTo r.now trip out.old.nregs r.now.len 0 ρ)
    }
{
    let mut here = block;
    let k_end = r.len;
    let mut k = 0;
    while k < k_end {
        for n in 0..k {
            here = require_pair(r.all[k], r.all[n], out, here, trip, head);
        }
        k += 1;
    }
    here
}

/// The test of the turn.
fn again_of(f: &Func, t: &Turn) -> Test
    requires { InTable f.now t.now × (t.now.head.id < f.now.nblocks) }
    ensures { result ≡ (loop_of f.now t.now).again }
{
    match f.blocks[t.head.id as usize].term {
        Term::Branch { test, .. } => test,
        _ => Test::Int {
            cond: Cond::Ne,
            w: Width::W64,
            lhs: imm(0),
            rhs: imm(0),
        },
    }
}

impl Cells {
    fn new() -> Cells
        ensures { CellsSized result }
    {
        Cells {
            all: [Cell {
                range: 0,
                start: Reg { id: 0 },
                disp: 0,
                w: Width::W8,
                class: Class::Int,
                load: None,
                store: None,
                cuts: false,
            }; CELLS],
            len: 0,
            of: [None; ROWS],
            first: 0,
        }
    }

    /// The cell of the access, which is added if the range has none there. None where a cell meets
    /// it and is not the same, or the table is full.
    fn place(&mut self, range: usize, start: Reg, a: Touch, class: Class) -> Option<usize>
        requires { CellsSized self.old }
        ensures { CellsSized self.new × ((k : ℕ) → result ≡ Option.some k → k < self.new.len) }
    {
        let mut found = None;
        for k in 0..self.len {
            let c = self.all[k];
            if c.range != range {
                continue;
            }
            if c.disp == a.addr.disp && c.w == a.w {
                found = Some(k);
            } else if overlap(a.addr.disp, a.w, c.disp, c.w) {
                return None;
            }
        }
        if let Some(k) = found {
            return Some(k);
        }
        if self.len == CELLS {
            return None;
        }
        self.all[self.len] = Cell {
            range,
            start,
            disp: a.addr.disp,
            w: a.w,
            class,
            load: None,
            store: None,
            cuts: class == Class::Int && a.w != Width::W64,
        };
        self.len += 1;
        Some(self.len - 1)
    }

    /// Lists the cells of the rows of ranges that stay. False where two meet and are not the same,
    /// or a cell's rows differ in class.
    fn fill(&mut self, f: &Func, t: &Turn, ranges: &Ranges) -> bool
        requires { CellsSized self.old × InTable f.now t.now × Tabled ranges.now }
        ensures { CellsSized self.new }
    {
        for row in 0..t.len() {
            let inst = t.row(f, row);
            let Some(a) = access(inst) else {
                continue;
            };
            if ranges.stride(row) != 0 {
                continue;
            }
            let held = class_in(f, inst);
            let class = match held {
                Some(c) => c,
                None => Class::Int,
            };
            let Some(k) = self.place(ranges.of_row(row), ranges.start(row), a, class) else {
                return false;
            };
            if let Some(c) = held {
                if c != self.all[k].class {
                    return false;
                }
            }
            if a.stores {
                self.all[k].store = Some(row);
            } else {
                self.all[k].load = Some(row);
            }
            self.of[row] = Some(k);
        }
        true
    }

    /// Whether each row of the cell can go to its register.
    fn goes_to_register(&self, f: &Func, t: &Turn, k: usize) -> bool
        requires { CellsSized self.now × InTable f.now t.now × (k < self.now.len) }
    {
        for row in 0..t.len() {
            if let Some(c) = self.of[row] {
                if c == k && !puts(f, t, row, t.row(f, row), self.all[k]) {
                    return false;
                }
            }
        }
        true
    }

    /// Copies the cell to the table, with each row of it.
    fn take(&mut self, from: &Cells, k: usize, rows: usize)
        requires { CellsSized self.old × CellsSized from.now × (k < from.now.len) × (rows ≤ 512) }
        ensures { CellsSized self.new }
    {
        if self.len == CELLS {
            return;
        }
        self.all[self.len] = from.all[k];
        for row in 0..rows {
            if let Some(c) = from.of[row] {
                if c == k {
                    self.of[row] = Some(self.len);
                }
            }
        }
        self.len += 1;
    }

    /// Takes from `from` the cells that are worth a register: stored ones first. False where a
    /// general cell that is stored finds no register, or no cell is left.
    fn choose(&mut self, from: &Cells, f: &Func, t: &Turn) -> bool
        requires { CellsSized self.old × CellsSized from.now × InTable f.now t.now }
        ensures { CellsSized self.new }
    {
        let (mut words, mut lanes, mut any_stored) = (0, 0, false);
        for pass in 0u32..2 {
            for k in 0..from.len {
                let c = from.all[k];
                let writes = is_some(c.store);
                if writes != (pass == 0) || !from.goes_to_register(f, t, k) {
                    continue;
                }
                if c.class == Class::Int {
                    let cost = if writes { stored_words(c.w) } else { 1 };
                    if words > MAX_WORDS || MAX_WORDS - words < cost {
                        if writes {
                            return false;
                        }
                        continue;
                    }
                    words += cost;
                } else {
                    let is_over = lanes >= MOST_LANES;
                    let cost = if is_over && !takes_lanes(f, t, c) {
                        REGISTER_WORDS
                    } else {
                        1
                    };
                    if is_over && (!writes || lanes.saturating_add(cost) > MOST_STORED_LANES) {
                        continue;
                    }
                    lanes = lanes.saturating_add(cost);
                }
                any_stored |= writes;
                self.take(from, k, t.len());
            }
        }
        any_stored || self.len >= 2
    }

    /// The cell's register.
    fn held(&self, k: usize) -> Reg
        requires { CellsSized self.now × (k < 128) }
        ensures { result ≡ cell_reg self.now k }
    {
        Reg {
            id: self.first + k as u32,
        }
    }

    /// The line that stands for the row.
    fn line(&self, inst: Inst, row: usize) -> Inst
        requires { CellsSized self.now × (row < 512) × HasCell self.now row }
        ensures { result ≡ line_for self.now inst row }
    {
        let Some(k) = self.of[row] else {
            return inst;
        };
        held_line(inst, self.all[k], self.held(k))
    }

    /// Whether the cell, of another range or not, lies clear of the access.
    fn spares(&self, ranges: &Ranges, row: usize, a: Touch) -> bool
        requires { CellsSized self.now × Tabled ranges.now × (row < 512) }
        ensures { result ≡ true → SparedBy self.now ranges.now row a }
    {
        for k in 0..self.len {
            let c = self.all[k];
            if c.range == ranges.of_row(row) && overlap(a.addr.disp, a.w, c.disp, c.w) {
                return false;
            }
        }
        true
    }

    /// Whether the row touches just what the cell says, with a line for a store.
    fn has_row(&self, f: &Func, t: &Turn, ranges: &Ranges, row: usize, a: Touch, k: usize) -> bool
        requires {
            CellsSized self.now
            × InTable f.now t.now
            × Tabled ranges.now
            × (row < len_of f.now t.now)
            × (k < self.now.len)
        }
        ensures { result ≡ true → RowOn f.now t.now self.now ranges.now row a k }
    {
        let c = self.all[k];
        c.range == ranges.of_row(row)
            && c.start.id == ranges.start(row).id
            && ranges.stride(row) == 0
            && c.disp == a.addr.disp
            && c.w == a.w
            && (!a.stores || is_some(c.store))
            && puts(f, t, row, t.row(f, row), c)
    }

    fn row_is_sound(&self, f: &Func, t: &Turn, ranges: &Ranges, row: usize) -> bool
        requires {
            CellsSized self.now
            × InTable f.now t.now
            × Tabled ranges.now
            × (row < len_of f.now t.now)
        }
        ensures { result ≡ true → RowSound f.now t.now self.now ranges.now row }
    {
        let cell = self.of[row];
        let Some(a) = access(t.row(f, row)) else {
            return cell.is_none();
        };
        match cell {
            Some(k) => k < self.len && self.has_row(f, t, ranges, row, a, k),
            None => self.spares(ranges, row, a),
        }
    }

    fn is_loaded(&self, f: &Func, t: &Turn, k: usize) -> bool
        requires { CellsSized self.now × InTable f.now t.now × (k < self.now.len) }
        ensures { result ≡ true → (u : ℕ) × LoadRow f.now t.now self.now k u }
    {
        let Some(load) = self.all[k].load else {
            return false;
        };
        if load >= t.len() || !self.is_row_of(load, k) {
            return false;
        }
        matches!(t.row(f, load), Inst::Load { .. })
    }

    /// Whether the cell has a row that stores it if it says so, and else one that loads it.
    fn cell_is_sound(&self, f: &Func, t: &Turn, k: usize) -> bool
        requires { CellsSized self.now × InTable f.now t.now × (k < self.now.len) }
        ensures { result ≡ true → CellSound f.now t.now self.now k }
    {
        let Some(store) = self.all[k].store else {
            return self.is_loaded(f, t, k);
        };
        if store >= t.len() || !self.is_row_of(store, k) {
            return false;
        }
        let Inst::Store { .. } = t.row(f, store) else {
            return false;
        };
        true
    }

    fn is_row_of(&self, row: usize, k: usize) -> bool
        requires { CellsSized self.now × (row < 512) }
        ensures { result ≡ true → cell_of self.now row ≡ Option.some k }
    {
        if let Some(c) = self.of[row] {
            return c == k;
        }
        false
    }

    /// Whether two cells of one range lie apart.
    fn lie_apart(&self, i: usize, k: usize) -> bool
        requires { CellsSized self.now × (i < self.now.len) × (k < self.now.len) }
        ensures { result ≡ true → PairSound self.now i k }
    {
        let (a, b) = (self.all[i], self.all[k]);
        a.range != b.range || !overlap(a.disp, a.w, b.disp, b.w)
    }

    /// Whether the cells are what the copy takes them to be.
    fn is_sound(&self, f: &Func, t: &Turn, ranges: &Ranges) -> bool
        requires { CellsSized self.now × InTable f.now t.now × Tabled ranges.now }
        ensures { result ≡ true → Sound f.now t.now self.now ranges.now }
    {
        for row in 0..t.len() {
            if !self.row_is_sound(f, t, ranges, row) {
                return false;
            }
        }
        for k in 0..self.len {
            if !self.cell_is_sound(f, t, k) {
                return false;
            }
            for i in 0..k {
                if !self.lie_apart(i, k) {
                    return false;
                }
            }
        }
        true
    }

    /// Makes a register for each cell.
    fn name(&mut self, out: &mut Func)
        requires { CellsSized self.old × Sized out.old }
        ensures {
            CellsSized self.new
            × Same self.old self.new
            × Sized out.new
            × Lines out.old out.new []
            × Named self.new out.old out.new
        }
    {
        self.first = out.nregs as u32;
        for k in 0..self.len {
            build::fresh(out, self.all[k].class);
        }
    }

    /// The turn's rows, or the lines that stand for them.
    fn write_rows(&self, f: &Func, t: &Turn, out: &mut Func)
        requires {
            CellsSized self.now
            × Found f.now t.now
            × Sized out.old
            × ((row : ℕ) → row < len_of f.now t.now → HasCell self.now row)
        }
        ensures {
            Sized out.new
            × Lines out.old out.new (map plain (body_of f.now t.now self.now (len_of f.now t.now)))
        }
    {
        let row_end = t.len();
        for row in 0..row_end {
            build::push(out, self.line(t.row(f, row), row));
        }
        let _kept = row_end; // The loop's invariant reads this.
    }

    fn addr(&self, k: usize) -> Addr
        requires { CellsSized self.now × (k < 128) }
        ensures { result ≡ cell_addr self.now k }
    {
        let c = self.all[k];
        Addr {
            base: Base::Reg { reg: c.start },
            index: Index::None,
            disp: c.disp,
        }
    }

    /// Loads each cell into its register.
    fn load_all(&self, out: &mut Func)
        requires { CellsSized self.now × Sized out.old }
        ensures {
            Sized out.new
            × ((ρ : Regs) → Lines out.old out.new (loads_of (kept_of self.now ρ) self.now.len))
        }
    {
        for k in 0..self.len {
            let load = Inst::Load {
                w: self.all[k].w,
                dst: self.held(k),
                addr: self.addr(k),
            };
            build::push(out, load);
        }
    }

    /// Stores each cell that the loop writes.
    fn store_all(&self, out: &mut Func)
        requires { CellsSized self.now × Sized out.old }
        ensures {
            Sized out.new
            × ((ρ : Regs) → Lines out.old out.new (stores_of (kept_of self.now ρ) self.now.len))
        }
    {
        for k in 0..self.len {
            if let Some(_) = self.all[k].store {
                let store = Inst::Store {
                    w: self.all[k].w,
                    addr: self.addr(k),
                    src: reg(self.held(k)),
                };
                build::push(out, store);
            }
        }
    }

    /// Finds the cells that are worth holding, if their tests are few, and checks them.
    fn plan(&mut self, f: &Func, t: &Turn, ranges: &Ranges) -> bool
        requires { CellsSized self.old × InTable f.now t.now × RangesSized ranges.now }
        ensures { CellsSized self.new × (result ≡ true → Sound f.now t.now self.new ranges.now) }
    {
        let mut all = Cells::new();
        if !all.fill(f, t, ranges) || !few_tests(ranges) {
            return false;
        }
        self.choose(&all, f, t) && self.is_sound(f, t, ranges)
    }
}

/// Whether a row of the turn stores.
pub fn has_store(f: &Func, t: &Turn) -> bool
    requires { InTable f.now t.now }
{
    for row in 0..t.len() {
        if let Inst::Store { .. } = t.row(f, row) {
            return true;
        }
    }
    false
}

/// Fills the block of tests, and writes the copy if some cell is worth holding. Returns whether
/// that leads to the copy.
pub fn copy_loop(f: &Func, out: &mut Func, tables: &Tables, t: &Turn, y: Try) -> bool
    requires {
        Sized out.old
        × Plain f.now t.now tables.now y
        × (Whole out.old
            → Under f.now t.now tables.now.plan.roles tables.now.plan.ranges y out.old.nregs
              × (y.tests.id < out.old.nblocks))
        × ((u : ℕ) → KeptAt f.now t.now tables.now.plan.roles u → ⊥)
    }
    ensures {
        Sized out.new
        × Tried f.now t.now tables.now.plan.roles tables.now.plan.ranges y out.old out.new true
    }
{
    let ranges = &tables.plan.ranges;
    let roles = &tables.plan.roles;
    let mut cells = Cells::new();
    if !cells.plan(f, t, ranges) {
        build::start(out, y.tests);
        build::end(out, y.tests, Term::Jump { to: t.head });
        return false;
    }
    cells.name(out);
    let top = build::label(out);
    let after = build::label(out);
    build::start(out, after);
    cells.store_all(out);
    build::end(out, after, Term::Jump { to: t.exit });
    build::start(out, top);
    cells.write_rows(f, t, out);
    let more = Term::Branch {
        test: again_of(f, t),
        yes: top,
        no: after,
    };
    build::end(out, top, more);
    build::start(out, y.tests);
    let some = require(out, y.tests, test(Cond::Ne, y.all, imm(0)), t.head);
    let counted = require_count(t, roles, out, some, y.count);
    let started = require_starts(f, t, roles, out, counted);
    let long = require(
        out,
        started,
        test(Cond::Uge, y.all, imm(LEAST_TURNS)),
        t.head,
    );
    let trip = Trip {
        all: y.all,
        turns: 1,
        way: y.way,
    };
    let here = require_clear(ranges, out, long, trip, t.head);
    cells.load_all(out);
    build::end(out, here, Term::Jump { to: top });
    true
}
