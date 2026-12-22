// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lets a load or a total line wait until each way first needs it. A way that never reads it
//! doesn't run it, and no way runs it more often than before. The fields of a value that several
//! arms read are then loaded in those arms, and take no register until there.

mod crowded;
mod passing;
pub mod rows;
mod sets;

ghost { from Rattle.mid.specs.Grown use RowsGrew, Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Checks.Sinking use AreRegisters, Numbered };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::analyses::Analyses;
use crate::edit;
use crate::motion::hoist::may_run_early;
use crate::sink::{EMPTY, LINES, Plan, Set, add, has, is_half, is_load};
use check_reshape::is_nop;
use ids::{Class, Label, Run};
use mid::{BLOCKS, Func, INSTS, Inst, REGS, Term};
use mid_func::build;
use mid_func::regs::{Regs, writes_memory};
use passing::{Writes, stopped_by};
use rows::{block_in_order, exits, read_by_end, read_by_row, target, written, written_by_row};
use sets::{ALL, both, either, is_empty, is_same, least, less, without_least};

/// How many times the sets are passed round the graph. Each loop around a block takes one more.
const MAX_PASSES: u32 = 64;

/// A line that would stand in more blocks than this stays.
const MAX_PLACES: u32 = 16;

#[derive(Drop)]
pub struct Tables {
    /// How many times rows write the register, and read it, up to 2.
    pub writers: [u8; REGS],
    pub readers: [u8; REGS],
    /// A move hands the register to one that several rows write. The steps of counters are among
    /// these, and they have a search of their own.
    pub is_given: [bool; REGS],
    /// One more than the last block in which a line that stays was seen to read the register.
    pub read_in: [usize; REGS],
    pub may_wait: [bool; INSTS],
    /// The row waits for a reader in its own block.
    pub waits_inside: [bool; INSTS],
    pub notes: [crowded::Note; REGS],
    /// For each line, itself and the waiting lines that it reads, through any others.
    pub needs: [Set; LINES],
    pub loads: Set,
    pub inside: Set,
    /// For each block: the lines that begin to wait in it, those that it reads, those that are read
    /// after its start and after its end, and those that still wait at its end.
    pub begun: [Set; BLOCKS],
    pub read: [Set; BLOCKS],
    pub live_in: [Set; BLOCKS],
    pub live_out: [Set; BLOCKS],
    pub waiting: [Set; BLOCKS],
    /// The loads whose bytes the block may write.
    pub spoiled: [Set; BLOCKS],
    /// Where in the order of blocks the next round begins.
    pub next: usize,
}

/// The number of the line in this row, if it waits.
fn number(f: &Func, plan: &Plan, row: usize) -> Option<usize>
    requires { Good f.now × (row < f.now.ninsts) }
    ensures { Numbered result }
{
    let k = plan.numbers[written(f, row)?] as usize;
    if k < LINES { Some(k) } else { None }
}

/// Whether the row writes the low half of a vector, and the next one the high half.
fn starts_pair(f: &Func, row: usize) -> bool
    requires { Good f.now × (row < f.now.ninsts) }
    ensures { IsTrue result → row + 1 < f.now.ninsts }
{
    if row + 1 >= f.ninsts {
        return false;
    }
    let (Some(low), Some(high)) = (written(f, row), written(f, row + 1)) else {
        return false;
    };
    matches!(f.classes[low], Class::Low) && high == low + 1
}

fn ends_pair(f: &Func, row: usize) -> bool
    requires { Good f.now × (row < f.now.ninsts) }
{
    match written(f, row) {
        Some(high) => matches!(f.classes[high], Class::High),
        None => false,
    }
}

/// Whether the row computes without memory, and a call follows it in the block. Layout makes one
/// instruction of an atomic load and the line that gives its address.
fn leads_to_call(f: &Func, b: usize, row: usize) -> bool
    requires { Good f.now × (b < BLOCKS) × (row < f.now.ninsts) }
    ensures { IsTrue result → row + 1 < f.now.ninsts }
{
    let insts = f.blocks[b].insts;
    row + 1 < f.ninsts
        && row + 1 < insts.first as usize + insts.len as usize
        && may_run_early(&f.insts[row])
        && matches!(f.insts[row + 1], Inst::Call { .. })
        && !ends_pair(f, row)
}

/// Whether a line that passes the block's end may be spared on some way.
fn parts(f: &Func, a: &Analyses, b: usize) -> bool
    requires { Good f.now × (b < f.now.nblocks) }
{
    match f.blocks[b].term {
        Term::Branch { .. } | Term::Switch { .. } => true,
        Term::Jump { .. } => a.graph.preds[target(f, b, 0)].len == 1,
        Term::Return { .. } | Term::Stuck => false,
    }
}

fn count(counts: &mut [u8; REGS], list: &Regs)
    requires { AreRegisters list.now }
{
    for j in 0..list.len {
        let r = list.regs[j].id as usize;
        counts[r] = counts[r].min(1) + 1;
    }
}

impl Tables {
    fn count_uses(&mut self, f: &Func, list: &mut Regs)
        requires { Good f.now × Room_ list.old }
        ensures { Room_ list.new }
    {
        for r in 0..f.nregs {
            self.writers[r] = 0;
            self.readers[r] = 0;
            self.is_given[r] = false;
            self.read_in[r] = 0;
        }
        for row in 0..f.ninsts {
            written_by_row(f, row, list);
            count(&mut self.writers, list);
            read_by_row(f, row, list);
            count(&mut self.readers, list);
        }
    }

    fn note_given(&mut self, f: &Func, list: &mut Regs)
        requires { Good f.now × Room_ list.old }
        ensures { Room_ list.new }
    {
        for row in 0..f.ninsts {
            if let Inst::Move { .. } = f.insts[row] {
                self.note_move(f, row, list);
            }
        }
    }

    fn note_move(&mut self, f: &Func, row: usize, list: &mut Regs)
        requires { Good f.now × Room_ list.old × (row < f.now.ninsts) }
        ensures { Room_ list.new }
    {
        let Some(dst) = written(f, row) else {
            return;
        };
        read_by_row(f, row, list);
        for j in 0..list.len {
            self.is_given[list.regs[j].id as usize] |= self.writers[dst] > 1;
        }
    }

    /// Whether the line is of a kind that may wait. The halves of a vector stay side by side.
    /// A line that computes from two values, which nothing else reads, would hold both for its own.
    fn is_patient(&self, f: &Func, inst: &Inst, dst: usize, operands: &Regs) -> bool
        requires { AreRegisters operands.now × (dst < REGS) }
    {
        let (mut holds_one, mut holds_more) = (false, false);
        for j in 0..operands.len {
            let r = operands.regs[j].id as usize;
            if self.writers[r] > 1 {
                return false;
            }
            if self.readers[r] == 1 {
                holds_more = holds_one;
                holds_one = true;
            }
        }
        self.writers[dst] == 1
            && matches!(f.classes[dst], Class::Int | Class::Float)
            && (is_load(inst) || (may_run_early(inst) && !holds_more && !self.is_given[dst]))
    }

    fn note_read_in(&mut self, b: usize, list: &Regs)
        requires { AreRegisters list.now × (b < BLOCKS) }
    {
        for j in 0..list.len {
            self.read_in[list.regs[j].id as usize] = b + 1;
        }
    }

    /// `stores` says that a later row of the block may write what the row loads.
    fn mark_row(&mut self, f: &Func, b: usize, row: usize, stores: bool, list: &mut Regs)
        requires { Good f.now × Room_ list.old × (b < BLOCKS) × (row < f.now.ninsts) }
        ensures { Room_ list.new }
    {
        let inst = &f.insts[row];
        read_by_row(f, row, list);
        let waits = match written(f, row) {
            Some(dst) => {
                self.read_in[dst] != b + 1
                    && !(stores && is_load(inst))
                    && self.is_patient(f, inst, dst, list)
                    && !is_half(f, row)
            }
            None => false,
        };
        self.may_wait[row] = waits;
        self.waits_inside[row] = false;
        if !waits {
            self.note_read_in(b, list);
        }
    }

    /// Marks the rows that may wait past the block's end. From the last row up, since a line that
    /// stays holds what it reads.
    fn mark(&mut self, f: &Func, b: usize, list: &mut Regs)
        requires { Good f.now × Room_ list.old × (b < f.now.nblocks) }
        ensures { Room_ list.new }
    {
        read_by_end(f, b, list);
        self.note_read_in(b, list);
        let insts = f.blocks[b].insts;
        let mut later = Writes::new();
        let mut row = insts.first as usize + insts.len as usize;
        while row > insts.first as usize {
            row -= 1;
            self.mark_row(f, b, row, later.stop(&f.insts[row]), list);
            if writes_memory(&f.insts[row]) {
                later.add(f.insts[row]);
            }
        }
    }

    /// The waiting lines that a reader of these registers needs.
    fn needed_by(&self, plan: &Plan, list: &Regs) -> Set
        requires { AreRegisters list.now }
    {
        let mut needed = EMPTY;
        for j in 0..list.len {
            let k = plan.numbers[list.regs[j].id as usize] as usize;
            if k < LINES {
                needed = either(needed, self.needs[k]);
            }
        }
        needed
    }

    /// The lines, with those that they need.
    fn with_needs(&self, lines: Set) -> Set {
        let (mut all, mut left) = (lines, lines);
        for counter in 0..LINES {
            let Some(k) = least(left) else {
                break;
            };
            all = either(all, self.needs[k]);
            left = without_least(left);
        }
        all
    }

    /// Gives the row the next number, if the plan has room.
    fn list_row(&mut self, f: &Func, plan: &mut Plan, b: usize, row: u32, list: &mut Regs)
        requires { Good f.now × Room_ list.old × (b < BLOCKS) × (row < f.now.ninsts) }
        ensures { Room_ list.new }
    {
        let k = plan.len;
        if k >= LINES {
            return;
        }
        let Some(dst) = written(f, row as usize) else {
            return;
        };
        read_by_row(f, row as usize, list);
        self.needs[k] = self.needed_by(plan, list);
        add(&mut self.needs[k], k);
        add(&mut self.begun[b], k);
        if is_load(&f.insts[row as usize]) {
            add(&mut self.loads, k);
        }
        if self.waits_inside[row as usize] {
            add(&mut self.inside, k);
        }
        plan.rows[k] = row;
        plan.numbers[dst] = k as u32;
        plan.len = k + 1;
    }

    fn list_block(&mut self, f: &Func, plan: &mut Plan, b: usize, list: &mut Regs)
        requires { Good f.now × Room_ list.old × (b < f.now.nblocks) }
        ensures { Room_ list.new }
    {
        let insts = f.blocks[b].insts;
        for row in insts.first..insts.first + insts.len {
            if self.may_wait[row as usize] {
                self.list_row(f, plan, b, row, list);
            }
        }
    }

    fn unmark(&mut self, f: &Func, b: usize)
        requires { Good f.now × (b < f.now.nblocks) }
    {
        let insts = f.blocks[b].insts;
        for row in insts.first as usize..insts.first as usize + insts.len as usize {
            self.may_wait[row] = false;
            self.waits_inside[row] = false;
        }
    }

    fn choose_in(&mut self, f: &Func, a: &Analyses, plan: &mut Plan, b: usize, list: &mut Regs)
        requires { Good f.now × Room_ list.old × (b < f.now.nblocks) }
        ensures { Room_ list.new }
    {
        let is_long = crowded::is_long(f, b);
        if parts(f, a, b) {
            self.mark(f, b, list);
        } else if is_long {
            self.unmark(f, b);
        } else {
            return;
        }
        if is_long {
            self.mark_crowded(f, b, list);
        }
        self.list_block(f, plan, b, list);
    }

    /// Picks the lines of this round, from the blocks that earlier rounds did not get to.
    fn choose(&mut self, f: &Func, a: &Analyses, plan: &mut Plan, list: &mut Regs)
        requires { Good f.now × Analyzed a.now f.now × Room_ list.old }
        ensures { Room_ list.new }
    {
        plan.len = 0;
        self.loads = EMPTY;
        self.inside = EMPTY;
        for r in 0..f.nregs {
            plan.numbers[r] = LINES as u32;
        }
        for b in 0..f.nblocks {
            self.begun[b] = EMPTY;
        }
        for i in self.next..a.graph.norder {
            if plan.len >= LINES {
                return;
            }
            self.next = i + 1;
            let b = block_in_order(f, a, i);
            self.choose_in(f, a, plan, b, list);
            // A long block may have more lines for the next round.
            if plan.len >= LINES && !is_empty(both(self.inside, self.begun[b])) {
                self.next = i;
            }
        }
    }

    /// What the lines that stay in the block read, and which loads they spoil.
    fn survey(&mut self, f: &Func, plan: &Plan, b: usize, list: &mut Regs)
        requires { Good f.now × Room_ list.old × (b < f.now.nblocks) }
        ensures { Room_ list.new }
    {
        read_by_end(f, b, list);
        let (mut read, mut spoiled) = (self.needed_by(plan, list), EMPTY);
        let insts = f.blocks[b].insts;
        for row in insts.first as usize..insts.first as usize + insts.len as usize {
            if number(f, plan, row).is_none() {
                read_by_row(f, row, list);
                read = either(read, self.needed_by(plan, list));
                if writes_memory(&f.insts[row]) {
                    let left = less(self.loads, spoiled);
                    spoiled = either(spoiled, stopped_by(f, plan, left, &f.insts[row]));
                }
            }
        }
        self.read[b] = read;
        self.spoiled[b] = spoiled;
        self.live_in[b] = less(read, self.begun[b]);
    }

    /// Returns whether the block's set grew.
    fn pass_live(&mut self, f: &Func, b: usize) -> bool
        requires { Good f.now × (b < f.now.nblocks) }
    {
        let mut after = EMPTY;
        for k in 0..exits(f, b) {
            after = either(after, self.live_in[target(f, b, k)]);
        }
        self.live_out[b] = after;
        let before = less(either(after, self.read[b]), self.begun[b]);
        let grew = !is_same(before, self.live_in[b]);
        self.live_in[b] = before;
        grew
    }

    /// Returns whether the sets settled.
    fn find_live(&mut self, f: &Func, a: &Analyses) -> bool
        requires { Good f.now × Analyzed a.now f.now }
    {
        for counter in 0..MAX_PASSES {
            let mut grew = false;
            let mut i = a.graph.norder;
            while i > 0 {
                i -= 1;
                grew |= self.pass_live(f, block_in_order(f, a, i));
            }
            if !grew {
                return true;
            }
        }
        false
    }

    /// The lines that are read from a block after this one on, and don't wait at its start.
    fn due_at_end(&self, f: &Func, plan: &Plan, b: usize) -> Set
        requires { Good f.now × (b < f.now.nblocks) }
    {
        let mut due = EMPTY;
        for k in 0..exits(f, b) {
            let to = target(f, b, k);
            due = either(due, less(self.live_in[to], plan.owed[to]));
        }
        due
    }

    /// Works out what waits at the block's end, and hands that on. Returns whether a set shrank.
    fn pass_waiting(&mut self, f: &Func, plan: &mut Plan, b: usize) -> bool
        requires { Good f.now × (b < f.now.nblocks) }
    {
        let mut waiting = plan.owed[b];
        let spoiled = both(waiting, self.spoiled[b]);
        if !is_empty(spoiled) {
            let due = self.with_needs(both(spoiled, self.live_out[b]));
            waiting = less(waiting, either(spoiled, due));
        }
        waiting = less(either(waiting, self.begun[b]), self.read[b]);
        let due = both(waiting, self.due_at_end(f, plan, b));
        waiting = less(waiting, self.with_needs(due));
        self.waiting[b] = waiting;
        hand_on(f, plan, b, waiting)
    }

    /// A line waits at a block's start if it does at the end of each block before it. Returns
    /// whether the sets settled.
    fn find_waiting(&mut self, f: &Func, a: &Analyses, plan: &mut Plan) -> bool
        requires { Good f.now × Analyzed a.now f.now }
    {
        'start: for b in 0..f.nblocks {
            plan.owed[b] = if b > 0 && a.graph.reached[b] {
                ALL
            } else {
                EMPTY
            };
        }
        // The check follows the edges of blocks that are not reached too.
        'unreached: for b in 0..f.nblocks {
            if !a.graph.reached[b] {
                self.waiting[b] = EMPTY;
                hand_on(f, plan, b, EMPTY);
            }
        }
        for counter in 0..MAX_PASSES {
            let mut shrank = false;
            for i in 0..a.graph.norder {
                shrank |= self.pass_waiting(f, plan, block_in_order(f, a, i));
            }
            if !shrank {
                return true;
            }
        }
        false
    }

    /// The lines that come to stand in the block.
    fn placed_in(&self, plan: &Plan, b: usize) -> Set
        requires { b < BLOCKS }
    {
        let came = either(plan.owed[b], self.begun[b]);
        both(less(came, self.waiting[b]), self.wanted(b))
    }

    fn crowded(&self, f: &Func, plan: &Plan) -> Set
        requires { Good f.now }
    {
        let mut places = [0u32; LINES];
        let mut crowded = EMPTY;
        for b in 0..f.nblocks {
            let mut left = self.placed_in(plan, b);
            for counter in 0..LINES {
                let Some(k) = least(left) else {
                    break;
                };
                places[k] = places[k].min(MAX_PLACES) + 1;
                if places[k] > MAX_PLACES {
                    add(&mut crowded, k);
                }
                left = without_least(left);
            }
        }
        crowded
    }

    /// Keeps the lines with too many places where they are, as if their blocks read them. Returns
    /// whether the sets settled.
    fn keep_crowded(&mut self, f: &Func, a: &Analyses, plan: &mut Plan) -> bool
        requires { Good f.now × Analyzed a.now f.now }
    {
        let crowded = self.crowded(f, plan);
        if is_empty(crowded) {
            return true;
        }
        for b in 0..f.nblocks {
            let kept = self.with_needs(both(self.begun[b], crowded));
            self.read[b] = either(self.read[b], kept);
        }
        self.find_waiting(f, a, plan)
    }

    /// A register is fresh where it is read and its line doesn't wait. Returns whether any line
    /// waits past the end of its block, or inside it.
    fn note_stale(&self, f: &Func, a: &Analyses, plan: &mut Plan) -> bool
        requires { Good f.now }
    {
        let mut moved = self.inside;
        for b in 0..f.nblocks {
            let fresh = less(self.live_in[b], plan.owed[b]);
            plan.stale[b] = if a.graph.reached[b] {
                less(ALL, fresh)
            } else {
                EMPTY
            };
            moved = either(moved, both(self.begun[b], self.waiting[b]));
        }
        !is_empty(moved)
    }

    fn search(&mut self, f: &Func, a: &Analyses, plan: &mut Plan, list: &mut Regs) -> bool
        requires { Good f.now × Analyzed a.now f.now × Room_ list.old }
        ensures { Room_ list.new }
    {
        self.count_uses(f, list);
        self.note_given(f, list);
        self.choose(f, a, plan, list);
        if plan.len == 0 {
            return false;
        }
        for b in 0..f.nblocks {
            self.survey(f, plan, b, list);
        }
        self.find_live(f, a)
            && self.find_waiting(f, a, plan)
            && self.keep_crowded(f, a, plan)
            && self.note_stale(f, a, plan)
    }

    /// The lines that are read in the block or after it.
    fn wanted(&self, b: usize) -> Set
        requires { b < BLOCKS }
    {
        either(self.live_out[b], self.read[b])
    }

    /// Writes the waiting lines that have to run before the row, last those that it reads, and gives
    /// those that still wait.
    fn write_due(
        &self,
        f: &Func,
        out: &mut Func,
        plan: &Plan,
        b: usize,
        row: usize,
        waiting: Set,
        list: &mut Regs,
    ) -> Set
        requires {
            Good f.now × Sized out.old × Room_ list.old × (b < BLOCKS) × (row < f.now.ninsts)
        }
        ensures { Sized out.new × RowsGrew out.old out.new × Room_ list.new }
    {
        if is_empty(waiting) {
            return waiting;
        }
        read_by_row(f, row, list);
        let spoiled = if writes_memory(&f.insts[row]) {
            stopped_by(f, plan, both(waiting, self.loads), &f.insts[row])
        } else {
            EMPTY
        };
        let kept = self.with_needs(both(spoiled, self.wanted(b)));
        let first = both(kept, waiting);
        let last = less(both(self.needed_by(plan, list), waiting), first);
        write_lines(f, out, plan, first);
        write_lines(f, out, plan, last);
        less(waiting, either(either(first, last), spoiled))
    }

    /// Writes the row unless it waits, and gives the lines that wait after it.
    fn rebuild_row(
        &self,
        f: &Func,
        out: &mut Func,
        plan: &Plan,
        b: usize,
        row: u32,
        mut waiting: Set,
        list: &mut Regs,
    ) -> Set
        requires {
            Good f.now × Sized out.old × Room_ list.old × (b < BLOCKS) × (row < f.now.ninsts)
        }
        ensures { Sized out.new × RowsGrew out.old out.new × Room_ list.new }
    {
        if is_nop(&f.insts[row as usize]) {
            build::push(out, Inst::Nop);
            return waiting;
        }
        if let Some(k) = number(f, plan, row as usize) {
            if has(&self.waiting[b], k) || has(&self.inside, k) {
                add(&mut waiting, k);
                return waiting;
            }
        }
        let mut left = self.write_due(f, out, plan, b, row as usize, waiting, list);
        // No line comes between the halves of a vector, or between a call and the line before it.
        if starts_pair(f, row as usize) || leads_to_call(f, b, row as usize) {
            left = self.write_due(f, out, plan, b, row as usize + 1, left, list);
        }
        edit::copy_insts(f, out, Run { first: row, len: 1 });
        left
    }

    fn rebuild(&self, f: &Func, out: &mut Func, plan: &Plan, b: usize, list: &mut Regs)
        requires { Good f.now × Sized out.old × (b < f.now.nblocks) × Room_ list.old }
        ensures { Sized out.new × Room_ list.new }
    {
        let label = Label { id: b as u32 };
        build::start(out, label);
        let block = &f.blocks[b];
        let mut waiting = plan.owed[b];
        for row in block.insts.first..block.insts.first + block.insts.len {
            waiting = self.rebuild_row(f, out, plan, b, row, waiting, list);
        }
        let due = both(less(waiting, self.waiting[b]), self.wanted(b));
        write_lines(f, out, plan, due);
        let term = edit::copy_term(f, out, block.term);
        build::end(out, label, term);
    }
}

/// Keeps waiting at the start of each block that follows only these lines. Returns whether a set
/// shrank.
fn hand_on(f: &Func, plan: &mut Plan, b: usize, waiting: Set) -> bool
    requires { Good f.now × (b < f.now.nblocks) }
{
    let mut shrank = false;
    for k in 0..exits(f, b) {
        let to = target(f, b, k);
        let left = both(plan.owed[to], waiting);
        shrank |= !is_same(left, plan.owed[to]);
        plan.owed[to] = left;
    }
    shrank
}

/// In the order of their numbers, in which a line follows those that it reads.
fn write_lines(f: &Func, out: &mut Func, plan: &Plan, lines: Set)
    requires { Sized out.old }
    ensures { Sized out.new × RowsGrew out.old out.new }
{
    let mut left = lines;
    for counter in 0..LINES {
        let Some(k) = least(left) else {
            return;
        };
        build::push(out, f.insts[plan.rows[k] as usize % INSTS]);
        left = without_least(left);
    }
}

/// One round. Writes the result to `spare` and what `check` reads to `plan`, and returns whether a
/// line moved. The search expects a register with one writer to be written above its readers, as in
/// SSA form. A line that comes to stand in several blocks leaves that form.
pub fn delay(f: &Func, spare: &mut Func, a: &Analyses, t: &mut Tables, plan: &mut Plan) -> bool
    requires { Good f.now × Sized spare.old × Analyzed a.now f.now }
    ensures { Sized spare.new }
{
    let mut list = Regs::new();
    if !t.search(f, a, plan, &mut list) {
        return false;
    }
    edit::begin(f, spare);
    edit::name_blocks(f, spare);
    for b in 0..f.nblocks {
        t.rebuild(f, spare, plan, b, &mut list);
    }
    true
}
