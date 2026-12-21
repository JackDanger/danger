// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The blocks of a loop, and which of them are copied. A set of them is a word of bits.

ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use INSTS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost {
  from Rattle.simplify.specs.TheConstants use motion-versions-search-blocks-MAX_BLOCKS as MAX_BLOCKS
};
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Turns };
ghost { from Rattle.simplify.specs.Checks.Versions use Listed };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::blocks::write_memory;
use crate::edit;
use crate::edit::Written;
use crate::unroll::peel::{Loop, code_in};
use ids::{ENTRY, Label, Run};
use mid::{Addr, Base, Cond, Func, Index, Inst, LISTS, Operand, Reg, Term, Test};
use mid_func::operand::same_addr;
use mid_func::regs::{edge, edges};
use support::run;

pub const MAX_BLOCKS: usize = 32;

/// The most blocks and instructions of a loop.
const MAX_COST: u32 = 96;

/// The most that its copies may add.
const MAX_GROWTH: u32 = 240;

#[derive(Drop)]
pub struct Blocks {
    /// In the order of the graph, the head first.
    pub list: [Label; MAX_BLOCKS],
    pub len: usize,
    /// Where each may go.
    pub next: [u32; MAX_BLOCKS],
    pub copied: u32,
    /// Where the copy is entered.
    pub start: usize,
    /// The blocks that finish a turn which leaves the copy. They are copied as they are, so that the
    /// loop keeps its one way in.
    pub tails: u32,
}

pub fn has(set: u32, k: usize) -> bool
    requires { k < MAX_BLOCKS }
{
    (set >> k) % 2 == 1
}

fn is_result(f: &Func, results: Run, r: Reg) -> bool {
    if !run::within(results, LISTS) {
        return true;
    }
    for k in 0..results.len {
        if f.results[(results.first + k) as usize].id == r.id {
            return true;
        }
    }
    false
}

fn sets_in(f: &Func, rows: Run, r: Reg) -> bool
    requires { rows.first + rows.len ≤ INSTS }
{
    for row in rows.first..rows.first + rows.len {
        match edit::written_by(&f.insts[row as usize]) {
            Written::One { dst } if dst.id == r.id => return true,
            Written::Many { results } if is_result(f, results, r) => return true,
            _ => {}
        }
    }
    false
}

/// Whether the rows make no call and write only ranges that are known.
fn are_plain(f: &Func, rows: Run) -> bool
    requires { rows.first + rows.len ≤ INSTS }
{
    for row in rows.first..rows.first + rows.len {
        if let Inst::Call { .. } | Inst::Bulk { .. } = f.insts[row as usize] {
            return false;
        }
    }
    true
}

fn has_load(f: &Func, rows: Run) -> bool
    requires { rows.first + rows.len ≤ INSTS }
{
    for row in rows.first..rows.first + rows.len {
        if let Inst::Load { .. } = f.insts[row as usize] {
            return true;
        }
    }
    false
}

fn stores_at(f: &Func, rows: Run, at: Addr) -> bool
    requires { rows.first + rows.len ≤ INSTS }
{
    for row in rows.first..rows.first + rows.len {
        if let Inst::Store { addr, .. } = f.insts[row as usize] {
            if same_addr(addr, at) {
                return true;
            }
        }
    }
    false
}

/// Where a test of two registers goes if they differ or the first is too large, and whether it asks
/// if they differ.
fn miss_of(term: Term) -> Option<(Label, bool)> {
    let Term::Branch {
        test: Test::Int {
            cond,
            rhs: Operand::Reg { .. },
            ..
        },
        yes,
        no,
    } = term
    else {
        return None;
    };
    match cond {
        Cond::Eq => Some((no, true)),
        Cond::Ne => Some((yes, true)),
        Cond::Ult => Some((no, false)),
        Cond::Uge => Some((yes, false)),
        _ => None,
    }
}

impl Blocks {
    pub fn new() -> Blocks {
        Blocks {
            list: [ENTRY; MAX_BLOCKS],
            len: 0,
            next: [0; MAX_BLOCKS],
            copied: 0,
            start: 0,
            tails: 0,
        }
    }

    pub fn rows(&self, f: &Func, k: usize) -> Run
        requires { Good f.now × Listed f.now self.now × (k < self.now.len) }
        ensures { Within_ result f.now.ninsts × (result.first + result.len ≤ INSTS) }
    {
        f.blocks[self.list[k].id as usize].insts
    }

    /// The set of the block alone, if it is in the loop.
    pub fn only(&self, b: Label) -> u32
        requires { self.now.len ≤ MAX_BLOCKS }
    {
        for k in 0..self.len {
            if self.list[k].id == b.id {
                return 1 << k;
            }
        }
        0
    }

    fn after(&self, f: &Func, k: usize) -> u32
        requires { Good f.now × Listed f.now self.now × (k < self.now.len) }
    {
        let term = &f.blocks[self.list[k].id as usize].term;
        let mut set = 0;
        for nth in 0..edges(term) {
            set |= self.only(edge(f, term, nth));
        }
        set
    }

    fn link(&mut self, f: &Func)
        requires { Good f.now × Listed f.now self.old }
        ensures { Listed f.now self.new }
    {
        let mut next = [0; MAX_BLOCKS];
        for k in 0..self.len {
            next[k] = self.after(f, k);
        }
        self.next = next;
    }

    fn add(&mut self, f: &Func, b: Label)
        requires { Listed f.now self.old × (self.old.len < MAX_BLOCKS) × (b.id < f.now.nblocks) }
        ensures { Listed f.now self.new × (self.new.len ≡ self.old.len + 1) }
    {
        self.list[self.len] = b;
        self.len += 1;
    }

    /// Lists the blocks of a short loop that holds no other.
    pub fn list(&mut self, turns: &Loop) -> bool
        requires { Turns turns.now }
        ensures { Listed turns.now.f.now self.new }
    {
        let a = turns.analyses;
        self.len = 0;
        let mut cost: u32 = 0;
        let (mut i, end) = (turns.first(), turns.end());
        while i < end {
            let b = a.graph.order[i];
            if self.len == MAX_BLOCKS || !a.loops.is_in(turns.head, b) {
                return false;
            }
            let k = self.len;
            self.add(turns.f, b);
            let lines = code_in(turns.f, self.rows(turns.f, k));
            cost = cost.saturating_add(lines).saturating_add(1);
            if cost > MAX_COST {
                return false;
            }
            i = turns.after(i);
        }
        self.link(turns.f);
        true
    }

    /// Whether no line of the loop writes the register.
    pub fn keep(&self, f: &Func, r: Reg) -> bool
        requires { Good f.now × Listed f.now self.now }
    {
        for k in 0..self.len {
            if sets_in(f, self.rows(f, k), r) {
                return false;
            }
        }
        true
    }

    pub fn keep_address(&self, f: &Func, at: Addr) -> bool
        requires { Good f.now × Listed f.now self.now }
    {
        if let Base::Reg { reg } = at.base {
            if !self.keep(f, reg) {
                return false;
            }
        }
        match at.index {
            Index::Scaled { reg, .. } => self.keep(f, reg),
            Index::None => true,
        }
    }

    fn store_on(&self, f: &Func, rows: Run) -> bool
        requires { Good f.now × Listed f.now self.now × (rows.first + rows.len ≤ INSTS) }
    {
        for row in rows.first..rows.first + rows.len {
            if let Inst::Store { addr, .. } = f.insts[row as usize] {
                if !self.keep_address(f, addr) {
                    return true;
                }
            }
        }
        false
    }

    /// Whether the copy stores at the address.
    pub fn store_at(&self, f: &Func, at: Addr) -> bool
        requires { Good f.now × Listed f.now self.now }
    {
        for k in 0..self.len {
            if has(self.copied, k) && stores_at(f, self.rows(f, k), at) {
                return true;
            }
        }
        false
    }

    /// Whether the copy stores at a place that moves.
    pub fn fill_memory(&self, f: &Func) -> bool
        requires { Good f.now × Listed f.now self.now }
    {
        for k in 0..self.len {
            if has(self.copied, k) && self.store_on(f, self.rows(f, k)) {
                return true;
            }
        }
        false
    }

    /// How many blocks of the copy store at a place that moves.
    pub fn filling(&self, f: &Func) -> u32
        requires { Good f.now × Listed f.now self.now }
    {
        let mut count: u32 = 0;
        for k in 0..self.len {
            let fills = has(self.copied, k) && self.store_on(f, self.rows(f, k));
            count = count.saturating_add(fills as u32);
        }
        count
    }

    /// Whether the copy writes memory.
    pub fn write_memory(&self, f: &Func) -> bool
        requires { Good f.now × Listed f.now self.now }
    {
        for k in 0..self.len {
            if has(self.copied, k) && write_memory(f, self.rows(f, k)) {
                return true;
            }
        }
        false
    }

    /// Whether each way aside is taken as after a look-up that missed: two values differ, or an
    /// index is too large.
    pub fn call_on_a_miss(&self, f: &Func) -> bool
        requires { Good f.now × Listed f.now self.now }
    {
        let mut compares = false;
        for k in 0..self.len {
            if !has(self.copied, k) || self.next[k] & !self.copied == 0 {
                continue;
            }
            let term = f.blocks[self.list[k].id as usize].term;
            let Some((miss, is_equality)) = miss_of(term) else {
                return false;
            };
            if self.only(miss) & self.copied != 0 {
                return false;
            }
            compares |= is_equality;
        }
        compares
    }

    /// How many copied blocks lead to the set.
    pub fn ways_into(&self, set: u32) -> u32
        requires { self.now.len ≤ MAX_BLOCKS }
    {
        let mut ways = 0u32;
        for k in 0..self.len {
            let leads = has(self.copied, k) && self.next[k] & set != 0;
            ways = ways.saturating_add(leads as u32);
        }
        ways
    }

    /// Copies none of the set, nor what leads only there.
    pub fn leave_out(&mut self, set: u32)
        requires { self.old.len ≤ MAX_BLOCKS }
        ensures {
            (self.new.len ≡ self.old.len)
            × (self.new.list ≡ self.old.list)
            × (self.new.start ≡ self.old.start)
        }
    {
        let mut copied: u32 = 0;
        for back in 0..self.len {
            let k = self.len - 1 - back;
            if has(self.copied & !set, k) && self.next[k] & (copied | 1) != 0 {
                copied |= 1 << k;
            }
        }
        self.copied = copied;
    }

    /// Whether the loop makes no call.
    pub fn are_plain(&self, f: &Func) -> bool
        requires { Good f.now × Listed f.now self.now }
    {
        for k in 0..self.len {
            if !are_plain(f, self.rows(f, k)) {
                return false;
            }
        }
        true
    }

    pub fn are_copied(&self) -> bool {
        self.copied.count_ones() as usize == self.len
    }

    /// Whether the copy has one way round.
    pub fn is_one_way(&self) -> bool
        requires { self.now.len ≤ MAX_BLOCKS }
    {
        for k in 0..self.len {
            if has(self.copied, k) && (self.next[k] & self.copied).count_ones() != 1 {
                return false;
            }
        }
        true
    }

    pub fn is_on_each_way(&self, block: usize) -> bool
        requires { self.now.len ≤ MAX_BLOCKS }
    {
        let mut entered: u32 = 1;
        for k in 0..self.len {
            if k != block && has(entered, k) {
                if has(self.next[k], 0) {
                    return false;
                }
                entered |= self.next[k];
            }
        }
        true
    }

    /// Marks the blocks that make no call and lie on such a way round.
    pub fn mark_copies(&mut self, f: &Func) -> bool
        requires { Good f.now × Listed f.now self.old }
        ensures { Listed f.now self.new × (T result → 0 < self.new.len) }
    {
        let mut entered: u32 = 1;
        let mut plain: u32 = 0;
        for k in 0..self.len {
            if has(entered, k) && are_plain(f, self.rows(f, k)) {
                entered |= self.next[k];
                plain |= 1 << k;
            }
        }
        let mut copied: u32 = 0;
        for back in 0..self.len {
            let k = self.len - 1 - back;
            if has(plain, k) && self.next[k] & (copied | 1) != 0 {
                copied |= 1 << k;
            }
        }
        self.copied = copied;
        has(copied, 0) && self.len > 0
    }

    /// The blocks of a first turn, up to where the copy starts.
    pub fn firsts(&self) -> u32
        requires { (self.now.len ≤ MAX_BLOCKS) × (self.now.start < self.now.len) }
    {
        let count = if self.start == 0 {
            self.len
        } else {
            self.start
        };
        u32::MAX >> (MAX_BLOCKS - count)
    }

    /// One round of the search for tails.
    fn tails_after(&self, tested: u32, known: u32) -> u32
        requires { (self.now.len ≤ MAX_BLOCKS) × (self.now.start < self.now.len) }
    {
        let mut tails = known;
        for k in 0..self.len {
            if has(tested | tails, k) {
                tails |= self.next[k] & !(1 << self.start);
            } else if has(self.copied, k) {
                tails |= self.next[k] & !self.copied;
            }
        }
        tails
    }

    /// The first of the last blocks, if they load and make no test. A turn that starts there stores
    /// what it has itself loaded.
    fn last_loads(&self, f: &Func) -> usize
        requires { Good f.now × Listed f.now self.now × (0 < self.now.len) }
        ensures { result < self.now.len }
    {
        let (mut first, mut loads) = (0, false);
        for back in 1..self.len {
            let k = self.len - back;
            let term = &f.blocks[self.list[k].id as usize].term;
            if !has(self.copied, k) || !matches!(*term, Term::Jump { .. }) {
                break;
            }
            loads |= has_load(f, self.rows(f, k));
            first = k;
        }
        if loads { first } else { 0 }
    }

    pub fn mark_start(&mut self, f: &Func)
        requires { Good f.now × Listed f.now self.old × (0 < self.old.len) }
        ensures {
            Listed f.now self.new × (self.new.len ≡ self.old.len) × (self.new.start < self.new.len)
        }
    {
        let first = self.last_loads(f);
        let mut entered = 0;
        for k in 0..first {
            entered |= self.next[k];
        }
        self.start = if entered >> first == 1 { first } else { 0 };
    }

    /// Marks the tails, where the blocks of `tested` may leave the copy at a test. Returns whether
    /// they and the copy are short.
    pub fn mark_tails(&mut self, f: &Func, tested: u32) -> bool
        requires { Good f.now × Listed f.now self.old × (self.old.start < self.old.len) }
        ensures {
            Listed f.now self.new
            × (self.new.len ≡ self.old.len)
            × (self.new.start ≡ self.old.start)
        }
    {
        let tails = self.tails_after(tested, self.tails_after(tested, 0));
        let mut cost: u32 = 0;
        for k in 0..self.len {
            let lines = code_in(f, self.rows(f, k)).saturating_add(1);
            let copies = 1
                + has(self.copied, k) as u32
                + has(tails, k) as u32
                + has(tested, k) as u32;
            cost = cost.saturating_add(lines.saturating_mul(copies));
        }
        self.tails = tails;
        cost <= MAX_GROWTH
    }
}
