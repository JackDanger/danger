// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Liveness at block boundaries. Only registers that are upward exposed in some block can be live
//! there, so only those are numbered, which keeps the sets small.

pub mod entries;
mod summary;
mod uses;

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Below, Shaped, addr_regs, operand_regs, test_regs };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, INSTS, REGS };
ghost { from Rattle.mid_flow.specs.Checked use LiveOk, num_at };
ghost { from Rattle.mid_flow.specs.Closed use at_entry, at_exit, entry_set, exit_set };
ghost { from Rattle.mid_flow.specs.Crossing use Crossing, NextBelow, NumbersStay, RegsBelow };
ghost { from Rattle.mid_flow.specs.Entries use EntriesFound, HasRows };
ghost { from Rattle.mid_flow.specs.Flow use Flowing };
ghost { from Rattle.mid_flow.specs.Sets use LiveSized, NumberIn, RowIn };
ghost { from Rattle.mid.types use Func };
ghost {
  from Rattle.mid_flow.specs.TheConstants use live-WORDS as WORDS, live_check-SET_WORDS as SET_WORDS
};
ghost { from Rattle.mid_flow.types use graph-Graph as Graph };
ghost { from Rattle.mid_func.specs.Fits use InstFits };

use crate::graph::Graph;
use crate::lists::Lists;
use entries::Entries;
use ids::{Label, Run};
use mid::{Addr, BLOCKS, Base, Func, INSTS, Index, Inst, Operand, REGS, Reg, Test};
use mid_func::regs::{Regs, edge, edges, reads, term_reads, writes};
use support::bitset;

/// The room for the bit sets of all blocks, in words of 64 bits.
pub const WORDS: usize = wide_limits::LIVE_WORDS;

/// No block.
const UNWRITTEN: u32 = BLOCKS as u32;

#[derive(Drop)]
pub struct Live {
    /// Whether the register is upward exposed: some block reads it before writing it.
    pub crosses: [bool; REGS],
    /// The number of each such register, and the register of each number.
    pub number: [u32; REGS],
    pub numbered: [Reg; REGS],
    pub count: usize,
    /// The sets or the lists had no room, so every numbered register counts as live everywhere.
    pub coarse: bool,
    /// A block's set is the words from `rank * stride` on.
    pub stride: usize,
    pub entry: [u64; WORDS],
    pub exit: [u64; WORDS],
    /// The numbers of the crossing registers that the blocks write.
    pub kept: [u32; INSTS],
    pub nkept: u32,
    /// The row at which each block's numbers end.
    pub kept_ends: [u32; BLOCKS],
    /// What the block in hand is passed.
    pub passed: [u64; WORDS],
    /// The block that wrote each register last.
    pub last_write: [u32; REGS],
    pub regs: Regs,
    pub lists: Lists,
    /// Whether an edge comes back to the block, by the graph's order.
    pub returns: [bool; BLOCKS],
    /// By the graph's order, the turn that last passed a block something, and that in which its
    /// entry set last grew.
    pub passed_at: [u32; BLOCKS],
    pub grown_at: [u32; BLOCKS],
    pub turn: u32,
    /// What `fill_entries` finds, in place of the sets.
    pub entries: Entries,
}

impl Live {
    pub fn fill(&mut self, g: &Graph, f: &Func)
        requires { Sized f.now × Shaped f.now × Flowing f.now g.now × LiveSized self.old }
        ensures { LiveOk self.new g.now f.now }
    {
        self.fill_entry_sets(g, f);
        if !self.coarse {
            self.fill_exits(g, f);
        }
    }

    /// Finds what is live at the entries alone, in rows that take room only for that. It leaves the
    /// sets as they were. If `entries.full`, something live may be missing.
    pub fn fill_entries(&mut self, g: &Graph, f: &Func)
        requires { Sized f.now × Shaped f.now × Flowing f.now g.now × LiveSized self.old }
        ensures { EntriesFound self.new g.now f.now }
    {
        self.note_uses(g, f);
        self.entries.settle(g, self.stride);
    }

    /// The first half of `fill_entries`, after which nothing counts as live yet.
    pub fn note_uses(&mut self, g: &Graph, f: &Func)
        requires { Sized f.now × Shaped f.now × Flowing f.now g.now × LiveSized self.old }
        ensures { EntriesFound self.new g.now f.now }
    {
        self.find_crossing(g, f);
        self.stride = bitset::words_for(self.count);
        let lacks_uses = self.lists.nblocks < g.norder;
        self.entries.clear(g.norder, self.stride, lacks_uses);
        uses::note_all(self, g, f);
    }

    /// These numbers of the word get no row.
    pub fn leave_out(&mut self, word: usize, bits: u64)
        requires { word < SET_WORDS }
        ensures {
            (self.new.count ≡ self.old.count)
            × (self.new.stride ≡ self.old.stride)
            × ((g : Graph) (f : Func) → EntriesFound self.old g f → EntriesFound self.new g f)
        }
    {
        self.entries.left_out[word] |= bits;
    }

    pub fn is_left_out(&self, reg: Reg) -> bool
        requires {
            (g : Graph) × (f : Func) × EntriesFound self.now g f
            × (reg.id < f.nregs)
            × (reg.id < REGS)
        }
    {
        if !self.crosses[reg.id as usize] {
            return false;
        }
        let number = self.number[reg.id as usize];
        self.entries.left_out[number as usize / 64] >> (number % 64) & 1 == 1
    }

    /// The second half, which may run again once more numbers are left out.
    pub fn settle_entries(&mut self, g: &Graph, f: &Func)
        requires { Flowing f.now g.now × EntriesFound self.old g.now f.now }
        ensures { EntriesFound self.new g.now f.now }
    {
        let lacks_uses = self.lists.nblocks < g.norder;
        self.entries.clear_rows(g.norder, self.stride, lacks_uses);
        self.entries.settle(g, self.stride);
    }

    fn fill_entry_sets(&mut self, g: &Graph, f: &Func)
        requires { Sized f.now × Shaped f.now × Flowing f.now g.now × LiveSized self.old }
        ensures { LiveOk self.new g.now f.now }
    {
        self.find_crossing(g, f);
        self.stride = bitset::words_for(self.count);
        let used = self.stride * g.norder;
        self.coarse = (used > WORDS) | (self.lists.nblocks < g.norder);
        if self.coarse {
            self.mark_all_live();
            return;
        }
        clear_first(&mut self.entry, used);
        summary::sum_lists(self);
        self.settle(g, f);
    }

    /// What is live at a block's exit is what is live at the entries of its successors.
    fn fill_exits(&mut self, g: &Graph, f: &Func)
        requires {
            Sized f.now
            × Shaped f.now
            × Flowing f.now g.now
            × LiveSized self.old
            × (self.old.stride * g.now.norder ≤ WORDS)
        }
        ensures { LiveSized self.new × NumbersStay self.old self.new }
    {
        let stride = self.stride;
        clear_first(&mut self.exit, stride * g.norder);
        for i in 0..g.norder {
            let first = i * stride;
            let term = &f.blocks[g.order[i].id as usize].term;
            for k in 0..edges(term) {
                let from = g.rank[edge(f, term, k).id as usize] as usize * stride;
                flow_back(&mut self.exit, first, &self.entry, from, stride);
            }
        }
    }

    /// The bound makes the loop end, and is above what a walk in postorder needs. What depends on
    /// the sets is checked (`live_check`, `check_rename`).
    fn settle(&mut self, g: &Graph, f: &Func)
        requires {
            Sized f.now
            × Shaped f.now
            × Flowing f.now g.now
            × LiveSized self.old
            × (self.old.stride * g.now.norder ≤ WORDS)
        }
        ensures { LiveSized self.new × NumbersStay self.old self.new }
    {
        self.clear_returns(g);
        self.turn = 0;
        let mut passes = 0;
        while passes < g.norder + 3 && self.propagate(g, f) {
            passes += 1;
        }
    }

    fn clear_returns(&mut self, g: &Graph)
        requires { LiveSized self.old × (g.now.norder ≤ BLOCKS) }
        ensures { LiveSized self.new × NumbersStay self.old self.new }
    {
        for i in 0..g.norder {
            self.returns[i] = false;
            self.passed_at[i] = 0;
            self.grown_at[i] = 0;
        }
    }

    /// The numbers of the registers live at the entry of a reached block.
    pub fn entry_set(&self, g: &Graph, block: Label) -> &[u64]
        requires { RowIn self.now g.now block.id × LiveSized self.now }
        ensures { result.now ≡ entry_set self.now g.now block.id }
    {
        let first = if self.coarse {
            0
        } else {
            g.rank[block.id as usize] as usize * self.stride
        };
        let sets = &self.entry[..];
        &sets[first..first + self.stride]
    }

    /// The numbers of the registers live at the exit of a reached block.
    pub fn exit_set(&self, g: &Graph, block: Label) -> &[u64]
        requires { RowIn self.now g.now block.id × LiveSized self.now }
        ensures { result.now ≡ exit_set self.now g.now block.id }
    {
        if self.coarse {
            return self.entry_set(g, block);
        }
        let first = g.rank[block.id as usize] as usize * self.stride;
        let sets = &self.exit[..];
        &sets[first..first + self.stride]
    }

    /// Which rows of `kept` are those of the nth block, whose lists are whole. The `min`s never
    /// bite. They let the clause hold with no invariant on `kept_ends`.
    fn kept_rows(&self, nth: usize) -> Run
        ensures { result.first + result.len ≤ INSTS }
    {
        let end = self.kept_ends[nth % BLOCKS].min(INSTS as u32);
        if nth == 0 {
            return Run { first: 0, len: end };
        }
        let first = self.kept_ends[(nth - 1) % BLOCKS].min(end);
        Run {
            first,
            len: end - first,
        }
    }

    pub fn at_entry(&self, g: &Graph, block: Label, reg: Reg) -> bool
        requires {
            RowIn self.now g.now block.id
            × (reg.id < REGS)
            × NumberIn self.now g.now reg.id
            × LiveSized self.now
        }
        ensures { result ≡ at_entry self.now g.now block.id reg.id }
    {
        self.crosses[reg.id as usize]
            && bitset::has(self.entry_set(g, block), self.number[reg.id as usize])
    }

    pub fn at_exit(&self, g: &Graph, block: Label, reg: Reg) -> bool
        requires {
            RowIn self.now g.now block.id
            × (reg.id < REGS)
            × NumberIn self.now g.now reg.id
            × LiveSized self.now
        }
        ensures { result ≡ at_exit self.now g.now block.id reg.id }
    {
        self.crosses[reg.id as usize]
            && bitset::has(self.exit_set(g, block), self.number[reg.id as usize])
    }

    /// The first of the rows that `fill_entries` found for a reached block.
    pub fn first_row(&self, g: &Graph, block: Label) -> u32
        requires { HasRows self.now g.now block.id }
        ensures { result < self.now.entries.nrows }
    {
        self.entries.first(g.rank[block.id as usize] as usize)
    }

    /// Whether those rows have the number.
    pub fn is_live_in(&self, g: &Graph, block: Label, number: u32) -> bool
        requires { HasRows self.now g.now block.id }
    {
        let mut link = self.first_row(g, block);
        while link != 0 {
            let row = self.entries.row(link);
            if row.word >= number / 64 {
                return row.word == number / 64 && (row.bits >> (number % 64)) & 1 == 1;
            }
            link = row.next;
        }
        false
    }

    /// The first number from `from` on in those rows. The walk ends at a bit at or past `count`,
    /// which names no register.
    pub fn next_live_in(&self, g: &Graph, block: Label, from: u32) -> bitset::Next
        requires { HasRows self.now g.now block.id }
        ensures { NextBelow result from self.now.count }
    {
        let mut link = self.first_row(g, block);
        while link != 0 {
            let row = self.entries.row(link);
            if let bitset::Next::Member { x } = row.next_from(from) {
                return self.if_numbered(x);
            }
            link = row.next;
        }
        bitset::Next::End
    }

    fn if_numbered(&self, x: u32) -> bitset::Next
        ensures { (from : ℕ) → from ≤ x → NextBelow result from self.now.count }
    {
        if (x as usize) < self.count {
            bitset::Next::Member { x }
        } else {
            bitset::Next::End
        }
    }

    fn mark_all_live(&mut self)
        requires {
            LiveSized self.old
            × (self.old.count ≤ REGS)
            × (self.old.stride ≡ self.old.count / 64 + 1)
        }
        ensures { LiveSized self.new × NumbersStay self.old self.new }
    {
        let stride = self.stride;
        clear_first(&mut self.entry, stride);
        for n in 0..self.count {
            bitset::add(&mut self.entry, n as u32);
        }
    }

    fn find_crossing(&mut self, g: &Graph, f: &Func)
        requires { Sized f.now × Shaped f.now × Flowing f.now g.now × LiveSized self.old }
        ensures {
            LiveSized self.new
            × Crossing self.new f.now.nregs
            × (self.new.lists.nblocks ≤ g.now.norder)
        }
    {
        for r in 0..f.nregs {
            self.crosses[r] = false;
            self.last_write[r] = UNWRITTEN;
        }
        self.count = 0;
        self.lists.clear();
        let i_end = g.norder;
        let mut i = 0;
        while i < i_end {
            let block = &f.blocks[g.order[i].id as usize];
            let b = g.order[i];
            for k in 0..block.insts.len {
                let inst = &f.insts[(block.insts.first + k) as usize];
                self.cross_line(f, inst, b);
            }
            term_reads(f, &block.term, &mut self.regs);
            self.number_exposed(b);
            self.lists.end_block();
            i += 1;
        }
    }

    /// Numbers what one line reads before the block writes it, and notes what it writes.
    fn cross_line(&mut self, f: &Func, inst: &Inst, b: Label)
        requires {
            Sized f.now
            × LiveSized self.old
            × Crossing self.old f.now.nregs
            × InstFits f.now inst.now
        }
        ensures {
            LiveSized self.new
            × Crossing self.new f.now.nregs
            × (self.new.lists.nblocks ≡ self.old.lists.nblocks)
        }
    {
        match *inst {
            Inst::Nop => {}
            Inst::Move { dst, src } => {
                self.expose(src, b);
                self.mark_written(dst, b);
            }
            Inst::Bin { dst, lhs, rhs, .. } | Inst::Lanes { dst, lhs, rhs, .. } => {
                self.expose(lhs, b);
                self.expose(rhs, b);
                self.mark_written(dst, b);
            }
            Inst::Zext { dst, src, .. } | Inst::AssumeFits { dst, src, .. } => {
                self.expose_reg(src, b);
                self.mark_written(dst, b);
            }
            Inst::Load { dst, addr, .. } | Inst::Lea { dst, addr } => {
                self.expose_addr(addr, b);
                self.mark_written(dst, b);
            }
            Inst::Store { addr, src, .. } => {
                self.expose_addr(addr, b);
                self.expose(src, b);
            }
            Inst::Set { test, dst } => {
                self.expose_test(test, b);
                self.mark_written(dst, b);
            }
            _ => {
                reads(f, inst, &mut self.regs);
                self.number_exposed(b);
                writes(f, inst, &mut self.regs);
                summary::note_last_writes(self, b);
            }
        }
    }

    fn mark_written(&mut self, reg: Reg, b: Label)
        requires { LiveSized self.old × ((n : ℕ) × Crossing self.old n × (reg.id < n)) }
        ensures {
            LiveSized self.new
            × (self.new.regs ≡ self.old.regs)
            × ((n : ℕ) → Crossing self.old n → reg.id < n → Crossing self.new n)
            × (self.new.lists.nblocks ≡ self.old.lists.nblocks)
        }
    {
        if self.last_write[reg.id as usize] != b.id {
            self.last_write[reg.id as usize] = b.id;
            self.lists.push_written(reg);
        }
    }

    fn expose_addr(&mut self, addr: Addr, b: Label)
        requires { LiveSized self.old × ((n : ℕ) × Crossing self.old n × Below n (addr_regs addr)) }
        ensures {
            LiveSized self.new
            × (self.new.regs ≡ self.old.regs)
            × ((n : ℕ) → Crossing self.old n → Below n (addr_regs addr) → Crossing self.new n)
            × (self.new.lists.nblocks ≡ self.old.lists.nblocks)
        }
    {
        if let Base::Reg { reg } = addr.base {
            self.expose_reg(reg, b);
        }
        if let Index::Scaled { reg, .. } = addr.index {
            self.expose_reg(reg, b);
        }
    }

    fn expose_test(&mut self, test: Test, b: Label)
        requires { LiveSized self.old × ((n : ℕ) × Crossing self.old n × Below n (test_regs test)) }
        ensures {
            LiveSized self.new
            × (self.new.regs ≡ self.old.regs)
            × ((n : ℕ) → Crossing self.old n → Below n (test_regs test) → Crossing self.new n)
            × (self.new.lists.nblocks ≡ self.old.lists.nblocks)
        }
    {
        match test {
            Test::Int { lhs, rhs, .. } => {
                self.expose(lhs, b);
                self.expose(rhs, b);
            }
            Test::Float { lhs, rhs, .. } => {
                self.expose_reg(lhs, b);
                self.expose_reg(rhs, b);
            }
        }
    }

    fn expose(&mut self, a: Operand, b: Label)
        requires { LiveSized self.old × ((n : ℕ) × Crossing self.old n × Below n (operand_regs a)) }
        ensures {
            LiveSized self.new
            × (self.new.regs ≡ self.old.regs)
            × ((n : ℕ) → Crossing self.old n → Below n (operand_regs a) → Crossing self.new n)
            × (self.new.lists.nblocks ≡ self.old.lists.nblocks)
        }
    {
        if let Operand::Reg { reg } = a {
            self.expose_reg(reg, b);
        }
    }

    /// Gives the register a number, if it has none.
    fn give_number(&mut self, reg: Reg)
        requires { LiveSized self.old × ((n : ℕ) × Crossing self.old n × (reg.id < n)) }
        ensures {
            LiveSized self.new
            × (self.new.regs ≡ self.old.regs)
            × ((n : ℕ)
                → Crossing self.old n
                → reg.id < n
                → Crossing self.new n × (num_at self.new reg.id < self.new.count))
            × (self.new.lists.nblocks ≡ self.old.lists.nblocks)
        }
    {
        if !self.crosses[reg.id as usize] {
            self.crosses[reg.id as usize] = true;
            self.number[reg.id as usize] = self.count as u32;
            self.numbered[self.count] = reg;
            self.count += 1;
        }
    }

    /// Numbers and lists the register, if no line of the block wrote it.
    fn expose_reg(&mut self, reg: Reg, b: Label)
        requires { LiveSized self.old × ((n : ℕ) × Crossing self.old n × (reg.id < n)) }
        ensures {
            LiveSized self.new
            × (self.new.regs ≡ self.old.regs)
            × ((n : ℕ) → Crossing self.old n → reg.id < n → Crossing self.new n)
            × (self.new.lists.nblocks ≡ self.old.lists.nblocks)
        }
    {
        if self.last_write[reg.id as usize] != b.id {
            self.give_number(reg);
            let number = self.number[reg.id as usize];
            self.lists.push_read(number);
        }
    }

    fn number_exposed(&mut self, b: Label)
        requires {
            LiveSized self.old × ((n : ℕ) × Crossing self.old n × RegsBelow self.old.regs n)
        }
        ensures {
            LiveSized self.new
            × (self.new.regs ≡ self.old.regs)
            × ((n : ℕ) → Crossing self.old n → RegsBelow self.old.regs n → Crossing self.new n)
            × (self.new.lists.nblocks ≡ self.old.lists.nblocks)
        }
    {
        for k in 0..self.regs.len {
            let reg = self.regs.regs[k];
            self.expose_reg(reg, b);
        }
    }

    /// Notes an edge from one block to another, each by its place in the order.
    fn note_return(&mut self, from: usize, to: usize)
        requires { LiveSized self.old × (to < BLOCKS) }
        ensures { LiveSized self.new × NumbersStay self.old self.new }
    {
        if to <= from {
            self.returns[to] = true;
        }
    }

    /// Adds the entry set at `from` to what the block in hand is passed, or starts with it.
    fn gather(&mut self, from: usize, is_first: bool)
        requires { LiveSized self.old × (from + self.old.stride ≤ WORDS) }
        ensures { LiveSized self.new × NumbersStay self.old self.new }
    {
        if is_first {
            for w in 0..self.stride {
                self.passed[w] = self.entry[from + w];
            }
            return;
        }
        for w in 0..self.stride {
            self.passed[w] |= self.entry[from + w];
        }
    }

    /// Adds what the nth block is passed to its entry set at `to`, but for what it writes. Returns
    /// whether that set grew.
    fn take_passed(&mut self, nth: usize, to: usize) -> bool
        requires { LiveSized self.old × (to + self.old.stride ≤ WORDS) }
        ensures { LiveSized self.new × NumbersStay self.old self.new }
    {
        let rows = self.kept_rows(nth);
        for k in rows.first..rows.first + rows.len {
            let x = self.kept[k as usize];
            self.passed[(x / 64) as usize % WORDS] &= !(1u64 << (x % 64));
        }
        let mut added = 0;
        for w in 0..self.stride {
            let through = self.passed[w] & !self.entry[to + w];
            self.entry[to + w] |= through;
            added |= through;
        }
        added != 0
    }

    /// Whether the entry set of a successor may have grown since the block was passed those sets
    /// last. Blocks are given by their place in the order. `propagate` stops on `returns`, so this
    /// reads every edge even once the block is due. A pass goes down the order, in which a forward
    /// edge's source comes before its target, so that the source sees its target's new set. Without
    /// either habit the sets come out smaller, and a check refuses them.
    fn is_due(&mut self, g: &Graph, f: &Func, nth: usize) -> bool
        requires {
            Sized f.now
            × Shaped f.now
            × Flowing f.now g.now
            × LiveSized self.old
            × (nth < g.now.norder)
        }
        ensures { LiveSized self.new × NumbersStay self.old self.new }
    {
        let term = &f.blocks[g.order[nth].id as usize].term;
        let mut due = false;
        for k in 0..edges(term) {
            let rank = g.rank[edge(f, term, k).id as usize] as usize;
            self.note_return(nth, rank);
            due |= self.grown_at[rank % BLOCKS] >= self.passed_at[nth % BLOCKS];
        }
        due
    }

    /// Passes a block, which has a successor, the entry sets of its successors. Returns whether its
    /// own grew.
    fn pass_all(&mut self, g: &Graph, f: &Func, nth: usize) -> bool
        requires {
            Sized f.now
            × Shaped f.now
            × Flowing f.now g.now
            × LiveSized self.old
            × (self.old.stride * g.now.norder ≤ WORDS)
            × (nth < g.now.norder)
        }
        ensures { LiveSized self.new × NumbersStay self.old self.new }
    {
        let stride = self.stride;
        let first = nth * stride;
        let term = &f.blocks[g.order[nth].id as usize].term;
        for k in 0..edges(term) {
            let from = g.rank[edge(f, term, k).id as usize] as usize * stride;
            self.gather(from, k == 0);
        }
        self.take_passed(nth, first)
    }

    /// The turn never reaches the limit; saturating spares the proof the count.
    fn note_turn(&mut self, nth: usize, grew: bool)
        requires { LiveSized self.old }
        ensures { LiveSized self.new × NumbersStay self.old self.new }
    {
        self.turn = self.turn.saturating_add(1);
        self.passed_at[nth % BLOCKS] = self.turn;
        if grew {
            self.grown_at[nth % BLOCKS] = self.turn;
        }
    }

    /// One pass in postorder. Returns whether the entry set of a block grew to which an edge comes
    /// back, so that its source saw a smaller one.
    fn propagate(&mut self, g: &Graph, f: &Func) -> bool
        requires {
            Sized f.now
            × Shaped f.now
            × Flowing f.now g.now
            × LiveSized self.old
            × (self.old.stride * g.now.norder ≤ WORDS)
        }
        ensures { LiveSized self.new × NumbersStay self.old self.new }
    {
        let mut grew = false;
        let mut i = g.norder;
        while i > 0 {
            i -= 1;
            if self.is_due(g, f, i) {
                let added = self.pass_all(g, f, i);
                self.note_turn(i, added);
                grew |= added && self.returns[i];
            }
        }
        grew
    }
}

fn clear_first(sets: &mut [u64], words: usize)
    requires { words ≤ length sets.old }
    ensures { length sets.new ≡ length sets.old }
{
    bitset::clear(&mut sets[0..words]);
}

/// Adds the entry set at `from` to the exit set at `to`.
fn flow_back(exit: &mut [u64], to: usize, entry: &[u64], from: usize, stride: usize)
    requires { (to + stride ≤ length exit.old) × (from + stride ≤ length entry.now) }
    ensures { length exit.new ≡ length exit.old }
{
    bitset::union(&mut exit[to..to + stride], &entry[from..from + stride]);
}
