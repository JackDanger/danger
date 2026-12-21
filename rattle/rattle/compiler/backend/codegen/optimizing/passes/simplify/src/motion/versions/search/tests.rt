// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tests at run time that a write misses the words.

ghost { from Rattle.simplify.specs.Kept use Good };
ghost {
  from Rattle.simplify.specs.TheConstants use motion-versions-search-tests-MAX_TESTS as MAX_TESTS
};
ghost { from Rattle.simplify.specs.Checks.Versions use Few, Listed };

use crate::edit;
use crate::edit::Written;
use crate::motion::versions::check::facts::turned;
use crate::motion::versions::search::blocks::{Blocks, has};
use crate::motion::versions::search::count::writer;
use crate::motion::versions::search::words::{NO_RANGE, Range, Words, written};
use crate::walk::memory::address::factor;
use ids::Run;
use mid::{Addr, Base, BinOp, Func, Index, Inst, Operand, Reg};
use mid_func::operand::{reg, same_addr, same_start};
use support::word;

pub const MAX_TESTS: usize = 8;

/// Writes that must miss a range of words. The test stands before `row`, or before the loop.
#[derive(Clone, Copy)]
pub struct Test {
    pub written: Range,
    pub words: Range,
    pub row: Option<u32>,
    pub bound: Option<Bound>,
}

/// A block of the loop by its place in the list, and a row of it.
pub type Line = (usize, u32);

/// The index of a write is at most `top`, from the line after `from` to the write at `to`.
#[derive(Clone, Copy)]
pub struct Bound {
    pub index: Reg,
    pub top: u64,
    from: Line,
    to: Line,
}

fn is_before(a: Line, b: Line) -> bool {
    a.0 < b.0 || (a.0 == b.0 && a.1 < b.1)
}

/// The largest index of a table that is tested whole.
const MAX_TOP: u64 = 0xffff;

/// The most that the line gives, by its form.
fn top_of(inst: Inst) -> u64 {
    match inst {
        Inst::Load { w, .. } => word::low(w, u64::MAX),
        Inst::Zext { from, .. } => word::low(from, u64::MAX),
        Inst::Bin {
            op: BinOp::And,
            rhs: Operand::Imm { bits },
            ..
        } => bits,
        _ => u64::MAX,
    }
}

/// The line that makes the index small, if each way to `to` passes it in the same turn.
fn bound_of(f: &Func, blocks: &Blocks, index: Reg, to: Line) -> Option<Bound>
    requires { Good f.now × Listed f.now blocks.now × (to.0 < blocks.now.len) }
{
    for k in 0..to.0 + 1 {
        let rows = blocks.rows(f, k);
        for row in rows.first..rows.first + rows.len {
            let (inst, from) = (f.insts[row as usize], (k, row));
            if writes(&inst, index) {
                let top = top_of(inst);
                let starts_between = k < blocks.start && blocks.start <= to.0;
                let leads = k == to.0 || (blocks.is_on_each_way(k) && !starts_between);
                let bound = Bound {
                    index,
                    top,
                    from,
                    to,
                };
                return (top <= MAX_TOP && leads && is_before(from, to)).then_some(bound);
            }
        }
    }
    None
}

/// All that the write may reach, if its index is small.
fn table(f: &Func, blocks: &Blocks, to: Line, range: Range) -> Option<(Range, Bound)>
    requires { Good f.now × Listed f.now blocks.now × (to.0 < blocks.now.len) }
{
    let Index::Scaled { reg: index, scale } = range.at.index else {
        return None;
    };
    let bound = bound_of(f, blocks, index, to)?;
    let spread = u32::try_from(bound.top.checked_mul(factor(scale))?).ok()?;
    let len = range.len.checked_add(spread)?;
    let mut at = range.at;
    at.index = Index::None;
    Some((Range { at, len }, bound))
}

/// Whether the table's address stays, or is a word that the version holds and no line stores.
fn stays_put(f: &Func, blocks: &Blocks, words: &Words, at: Addr) -> bool
    requires { Good f.now × Listed f.now blocks.now × Few words.now }
{
    let Base::Reg { reg: base } = at.base else {
        return true;
    };
    match writer(f, blocks, reg(base)) {
        Some(Inst::Load { w, addr, .. }) => {
            words.at(w, addr).is_some() && !blocks.store_at(f, addr)
        }
        Some(_) => blocks.keep_address(f, at),
        None => true,
    }
}

fn writes(inst: &Inst, r: Reg) -> bool {
    matches!(edit::written_by(inst), Written::One { dst } if dst.id == r.id)
}

#[derive(Drop)]
pub struct Tests {
    pub of: [Test; MAX_TESTS],
    pub len: usize,
    /// Each write has tests of its own, right before it.
    pub at_each: bool,
}

/// The range with its counter as the index, so that what stays leaves the loop.
fn upright(f: &Func, blocks: &Blocks, range: Range) -> Range
    requires { Good f.now × Listed f.now blocks.now }
{
    let (Base::Reg { reg: base }, Some(at)) = (range.at.base, turned(range.at)) else {
        return range;
    };
    match writer(f, blocks, reg(base)) {
        Some(Inst::Load { addr, .. }) if blocks.store_at(f, addr) => Range { at, ..range },
        None | Some(Inst::Load { .. }) => range,
        Some(_) => Range { at, ..range },
    }
}

impl Test {
    fn stays_in(&self) -> bool {
        self.row.is_some() && self.bound.is_none()
    }

    fn is_in(&self, rows: Run) -> bool {
        match self.row {
            Some(row) => rows.first <= row && row - rows.first < rows.len,
            None => false,
        }
    }
}

impl Tests {
    pub fn new() -> Tests {
        let test = Test {
            written: NO_RANGE,
            words: NO_RANGE,
            row: None,
            bound: None,
        };
        Tests {
            of: [test; MAX_TESTS],
            len: 0,
            at_each: false,
        }
    }

    /// A test that stands earlier among the rows, or before the loop, takes the new one in if it
    /// can. Returns whether there was room.
    fn ask(&mut self, new: Test, rows: Run) -> bool
        requires { self.old.len ≤ MAX_TESTS }
        ensures { self.new.len ≤ MAX_TESTS }
    {
        for t in 0..self.len {
            let test = self.of[t];
            let is_before = match new.row {
                Some(_) => test.is_in(rows),
                None => test.row.is_none(),
            };
            let is_plain = test.bound.is_none() && new.bound.is_none();
            if is_before && is_plain && !self.at_each && same_addr(test.words.at, new.words.at) {
                if let Some(both) = test.written.joined(new.written) {
                    self.of[t].written = both;
                    return true;
                }
            }
        }
        if self.len == MAX_TESTS {
            return false;
        }
        self.of[self.len] = new;
        self.len += 1;
        true
    }

    fn ask_all(&mut self, words: &Words, like: Test, rows: Run) -> bool
        requires { (self.old.len ≤ MAX_TESTS) × Few words.now }
        ensures { self.new.len ≤ MAX_TESTS }
    {
        for g in 0..words.ngroups {
            let words = words.groups[g];
            let new = Test { words, ..like };
            let is_beside = like.bound.is_none() && same_start(like.written.at, words.at);
            if !is_beside && !self.ask(new, rows) {
                return false;
            }
        }
        true
    }

    fn find_in(&mut self, f: &Func, blocks: &Blocks, words: &Words, k: usize) -> bool
        requires {
            Good f.now
            × Listed f.now blocks.now
            × Few words.now
            × (self.old.len ≤ MAX_TESTS)
            × (k < blocks.now.len)
        }
        ensures { self.new.len ≤ MAX_TESTS }
    {
        let rows = blocks.rows(f, k);
        for row in rows.first..rows.first + rows.len {
            if let Some(range) = written(&f.insts[row as usize]) {
                let (written, bound) = match table(f, blocks, (k, row), range) {
                    Some((all, bound)) if stays_put(f, blocks, words, all.at) => (all, Some(bound)),
                    _ => (upright(f, blocks, range), None),
                };
                let stays = !self.at_each && blocks.keep_address(f, written.at);
                let like = Test {
                    written,
                    words: NO_RANGE,
                    row: if stays { None } else { Some(row) },
                    bound,
                };
                if !self.ask_all(words, like, rows) {
                    return false;
                }
            }
        }
        true
    }

    /// Returns whether there was room.
    pub fn find(&mut self, f: &Func, blocks: &Blocks, words: &Words) -> bool
        requires { Good f.now × Listed f.now blocks.now × Few words.now }
        ensures { self.new.len ≤ MAX_TESTS }
    {
        self.len = 0;
        for k in 0..blocks.len {
            if has(blocks.copied, k) && !self.find_in(f, blocks, words, k) {
                return false;
            }
        }
        true
    }

    pub fn has_table(&self) -> bool
        requires { self.now.len ≤ MAX_TESTS }
    {
        for t in 0..self.len {
            if self.of[t].bound.is_some() {
                return true;
            }
        }
        false
    }

    /// The tests whose index is known to be small before the line.
    pub fn bounded_at(&self, at: Line) -> u64
        requires { self.now.len ≤ MAX_TESTS }
    {
        let mut set = 0;
        for t in 0..self.len {
            if let Some(bound) = self.of[t].bound {
                set |= ((is_before(bound.from, at) && !is_before(bound.to, at)) as u64) << t;
            }
        }
        set
    }

    /// A test in each turn costs two lines, but one of a table leaves the loop.
    pub fn cost(&self) -> u32
        requires { self.now.len ≤ MAX_TESTS }
    {
        let mut cost: u32 = 0;
        for t in 0..self.len {
            cost = cost.saturating_add(if self.of[t].stays_in() { 2 } else { 0 });
        }
        cost
    }

    /// How many are of a write at an index.
    pub fn moving(&self) -> u32
        requires { self.now.len ≤ MAX_TESTS }
    {
        let mut count: u32 = 0;
        for t in 0..self.len {
            let moves = matches!(self.of[t].written.at.index, Index::Scaled { .. });
            count = count.saturating_add(moves as u32);
        }
        count
    }

    /// Whether the test before it stands elsewhere.
    pub fn is_first_at_row(&self, t: usize) -> bool
        requires { t < MAX_TESTS }
    {
        t == 0 || self.of[t - 1].row != self.of[t].row
    }

    pub fn has_fixed(&self) -> bool
        requires { self.now.len ≤ MAX_TESTS }
    {
        for t in 0..self.len {
            if self.of[t].row.is_none() {
                return true;
            }
        }
        false
    }

    fn any_in(&self, rows: Run) -> bool
        requires { self.now.len ≤ MAX_TESTS }
    {
        for t in 0..self.len {
            if self.of[t].is_in(rows) {
                return true;
            }
        }
        false
    }

    pub fn count_in(&self, rows: Run) -> u32
        requires { self.now.len ≤ MAX_TESTS }
    {
        let mut count: u32 = 0;
        for t in 0..self.len {
            let stays = self.of[t].is_in(rows) && self.of[t].stays_in();
            count = count.saturating_add(stays as u32);
        }
        count
    }

    /// The blocks that make a test.
    pub fn blocks(&self, f: &Func, blocks: &Blocks) -> u32
        requires { Good f.now × Listed f.now blocks.now × (self.now.len ≤ MAX_TESTS) }
    {
        let mut set = 0;
        for k in 0..blocks.len {
            if self.any_in(blocks.rows(f, k)) {
                set |= 1 << k;
            }
        }
        set
    }
}
