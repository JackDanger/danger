// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Moves a load, or a total line of at most one operand, down to the arm that reads it, so that the
//! other ways do not run it. The payload of a `Result` then waits for the test of its tag.
//! `merged`, `ranks` and `packs` are superword vectorization.

pub mod check;
pub mod delay;
pub mod merged;
pub mod packs;
pub mod ranks;
pub mod steps;

ghost { from Rattle.bits_theory.specs.Sets use member };
ghost { from Rattle.mid.specs.Grown use RowsGrew, Sized };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from Rattle.simplify.specs.TheConstants use sink-LINES as LINES };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::analyses::Analyses;
use crate::blocks::{in_order, write_memory};
use crate::edit;
use crate::edit::Written;
use crate::link::Link;
use crate::motion::hoist::is_total;
use crate::ssa::roles::Roles;
use check_reshape::is_nop;
use ids::{Label, Run};
use mid::{BLOCKS, BinOp, Func, INSTS, Inst, REGS, Reg};
use mid_flow::loops::Within;
use mid_func::build;
use mid_func::operand::same;
use mid_func::regs::{Regs, edge, edges, reads, term_reads, writes_memory};
use support::bitset;

/// How many words hold a set of lines. `delay::sets` spells out both.
pub const WORDS: usize = 2;

/// How many lines one round moves.
pub const LINES: usize = 64 * WORDS;

/// How many blocks down a line may go.
const MAX_DROP: u32 = 24;

/// How far up a block's parents a question looks.
const MAX_CLIMB: u32 = 64;

/// A set of the lines that move, by their numbers.
pub type Set = [u64; WORDS];

pub const EMPTY: Set = [0; WORDS];

/// What `check` reads.
#[derive(Drop)]
pub struct Plan {
    /// The row of each line that moves.
    pub rows: [u32; LINES],
    pub len: usize,
    /// For each register, the number of the line that writes it, or `LINES` and up for none.
    pub numbers: [u32; REGS],
    /// Where each block begins: the lines whose register the new function has not written, and
    /// those that it may still run.
    pub stale: [Set; BLOCKS],
    pub owed: [Set; BLOCKS],
}

#[derive(Drop)]
pub struct Tables {
    pub plan: Plan,
    pub steps: steps::Tables,
    pub delay: delay::Tables,
    /// For each register, the lowest block above all that read it.
    pub readers: [Option<Label>; REGS],
    /// For each block, the list of the lines that move to it, by their numbers, and the same as a
    /// set.
    pub first: [Link; BLOCKS],
    pub next: [Link; LINES],
    pub paid: [Set; BLOCKS],
    /// How many edges enter the block. The check follows those of blocks that are not reached too.
    pub entries: [u32; BLOCKS],
    /// The block writes no memory.
    pub is_still: [bool; BLOCKS],
    pub regs: Regs,
}

pub fn has(set: &Set, k: usize) -> bool
    requires { k < LINES }
    ensures { result ≡ member set.now k }
{
    bitset::has(set, k as u32)
}

pub fn add(set: &mut Set, k: usize)
    requires { k < LINES }
    ensures { (y : ℕ) → member set.new y ≡ (eqb y k || member set.old y) }
{
    bitset::add(set, k as u32);
}

pub fn remove(set: &mut Set, k: usize)
    requires { k < LINES }
    ensures { (y : ℕ) → member set.new y ≡ (not (eqb y k) && member set.old y) }
{
    bitset::remove(set, k as u32);
}

/// Whether each member of `part` is in `set`.
pub fn includes(set: &Set, part: &Set) -> bool
    ensures { T result → (y : ℕ) → T (member part.now y) → T (member set.now y) }
{
    bitset::is_subset(part, set)
}

fn is_upper(op: BinOp) -> bool {
    matches!(op, BinOp::MulHigh | BinOp::MulHighSigned)
}

fn are_halves(first: &Inst, second: &Inst) -> bool {
    let (
        Inst::Bin { op, lhs, rhs, .. },
        Inst::Bin {
            op: other,
            lhs: left,
            rhs: right,
            ..
        },
    ) = (*first, *second)
    else {
        return false;
    };
    let is_pair = match (op, other) {
        (BinOp::Mul, upper) | (upper, BinOp::Mul) => is_upper(upper),
        _ => false,
    };
    is_pair && same(lhs, left) && same(rhs, right)
}

/// Whether the row is one half of a product and stands beside the other, so that one instruction
/// gives both.
pub fn is_half(f: &Func, row: usize) -> bool
    requires { Good f.now × (row < f.now.ninsts) }
{
    (row > 0 && are_halves(&f.insts[row - 1], &f.insts[row]))
        || (row + 1 < f.ninsts && are_halves(&f.insts[row], &f.insts[row + 1]))
}

impl Tables {
    fn reset(&mut self, f: &Func)
        requires { Good f.now }
        ensures { Room_ self.new.regs × (self.new.plan.len ≡ 0) }
    {
        self.plan.len = 0;
        self.regs = Regs::new();
        for r in 0..f.nregs {
            self.readers[r] = None;
            self.plan.numbers[r] = LINES as u32;
        }
        for b in 0..f.nblocks {
            self.first[b] = Link::End;
            self.paid[b] = EMPTY;
            self.plan.stale[b] = EMPTY;
            self.plan.owed[b] = EMPTY;
            self.is_still[b] = !write_memory(f, f.blocks[b].insts);
        }
        count_entries(f, &mut self.entries);
    }

    /// The registers of `regs` are read in the block.
    fn note_reads(&mut self, a: &Analyses, at: Label)
        requires { Room_ self.old.regs }
        ensures { (self.new.regs ≡ self.old.regs) × (self.new.plan ≡ self.old.plan) }
    {
        for k in 0..self.regs.len {
            let row = self.regs.regs[k].id as usize % REGS;
            self.readers[row] = match self.readers[row] {
                Some(other) => Some(above_both(a, other, at)),
                None => Some(at),
            };
        }
    }

    /// Whether the line, which reads `regs`, is one that may move.
    fn may_move(&self, roles: &Roles, inst: &Inst, dst: Reg) -> bool
        requires { Room_ self.now.regs }
    {
        for k in 0..self.regs.len {
            let reg = self.regs.regs[k];
            if reg.id as usize >= REGS || roles.is_phi(reg) {
                return false;
            }
        }
        (dst.id as usize) < REGS
            && !roles.is_phi(dst)
            && (is_load(inst) || (is_total(inst) && self.regs.len <= 1))
    }

    /// The lowest block on the way from `from` to `goal` that spares another way the line. Each
    /// block is entered from the one above it alone, and a load passes none that writes memory.
    fn lowest(&self, f: &Func, a: &Analyses, from: Label, goal: Label, loads: bool) -> Label
        requires { Good f.now × Analyzed a.now f.now }
    {
        let mut lowest = from;
        let mut at = from;
        for counter in 0..MAX_DROP {
            let is_barred = loads && at.id != from.id && !self.is_still[at.id as usize % BLOCKS];
            if at.id == goal.id || is_barred {
                return lowest;
            }
            let Some(below) = child_towards(a, at, goal) else {
                return lowest;
            };
            if self.entries[below.id as usize % BLOCKS] != 1 {
                return lowest;
            }
            if has_other_way(f, a, at, below) {
                lowest = below;
            }
            at = below;
        }
        lowest
    }

    /// The row goes from its block down to `to`, and is owed in each block on the way.
    fn send(&mut self, a: &Analyses, row: u32, dst: Reg, from: Label, to: Label)
        requires { self.old.plan.len < LINES }
        ensures { (self.new.plan.len ≡ self.old.plan.len + 1) × (self.new.regs ≡ self.old.regs) }
    {
        let k = self.plan.len;
        self.plan.rows[k % LINES] = row;
        self.plan.numbers[dst.id as usize % REGS] = k as u32;
        self.plan.len += 1;
        self.next[k % LINES] = self.first[to.id as usize % BLOCKS];
        self.first[to.id as usize % BLOCKS] = Link::Row { row: k as u32 };
        add(&mut self.paid[to.id as usize % BLOCKS], k);
        let mut at = to;
        for counter in 0..MAX_DROP {
            if at.id == from.id {
                return;
            }
            add(&mut self.plan.owed[at.id as usize % BLOCKS], k);
            at = parent(a, at);
        }
    }

    /// Where the row is to stand. `spoilt` says that a later row of its block writes memory.
    fn place(&mut self, f: &Func, a: &Analyses, roles: &Roles, b: Label, row: u32, spoilt: bool)
        requires {
            Good f.now
            × Analyzed a.now f.now
            × Room_ self.old.regs
            × (row < f.now.ninsts)
            × (self.old.plan.len ≤ LINES)
        }
        ensures { Room_ self.new.regs × (self.new.plan.len ≤ LINES) }
    {
        let inst = &f.insts[row as usize];
        reads(f, inst, &mut self.regs);
        let mut to = b;
        if let Written::One { dst } = edit::written_by(inst) {
            if let Some(goal) = self.readers[dst.id as usize % REGS] {
                if self.plan.len < LINES
                    && !(spoilt && is_load(inst))
                    && self.may_move(roles, inst, dst)
                    && !is_half(f, row as usize)
                    && dominates(a, b, goal)
                {
                    to = self.lowest(f, a, b, goal, is_load(inst));
                }
            }
            if to.id != b.id {
                self.send(a, row, dst, b, to);
            }
        }
        self.note_reads(a, to);
    }

    /// From the last row up, so that each line's readers have their places before it.
    fn place_block(&mut self, f: &Func, a: &Analyses, roles: &Roles, b: Label)
        requires {
            Good f.now
            × Analyzed a.now f.now
            × Room_ self.old.regs
            × (b.id < f.now.nblocks)
            × (self.old.plan.len ≤ LINES)
        }
        ensures { Room_ self.new.regs × (self.new.plan.len ≤ LINES) }
    {
        let block = &f.blocks[b.id as usize];
        term_reads(f, &block.term, &mut self.regs);
        self.note_reads(a, b);
        let mut spoilt = false;
        let mut row = block.insts.first + block.insts.len;
        while row > block.insts.first {
            row -= 1;
            self.place(f, a, roles, b, row, spoilt);
            spoilt |= writes_memory(&f.insts[row as usize]);
        }
    }

    /// A line's register is stale everywhere but below its new place.
    fn note_stale(&mut self, a: &Analyses) {
        self.plan.stale[0] = [u64::MAX; WORDS];
        for i in 1..a.graph.norder {
            let b = a.graph.order[i % BLOCKS];
            let above = parent(a, b).id as usize % BLOCKS;
            for w in 0..WORDS {
                let left = self.plan.stale[above][w] & !self.paid[above][w];
                self.plan.stale[b.id as usize % BLOCKS][w] = left;
            }
        }
    }

    fn has_moved(&self, f: &Func, row: u32) -> bool {
        match edit::written_by(&f.insts[row as usize % INSTS]) {
            Written::One { dst } => (self.plan.numbers[dst.id as usize % REGS] as usize) < LINES,
            Written::None | Written::Many { .. } => false,
        }
    }

    fn rebuild(&self, f: &Func, out: &mut Func, b: Label)
        requires { Good f.now × Sized out.old × (b.id < f.now.nblocks) }
        ensures { Sized out.new }
    {
        build::start(out, b);
        let mut moved = self.first[b.id as usize];
        for counter in 0..LINES {
            if let Link::Row { row: k } = moved {
                let row = self.plan.rows[k as usize % LINES];
                build::push(out, f.insts[row as usize % INSTS]);
                moved = self.next[k as usize % LINES];
            } else {
                break;
            }
        }
        let insts = f.blocks[b.id as usize].insts;
        for row in insts.first..insts.first + insts.len {
            if is_nop(&f.insts[row as usize]) {
                build::push(out, Inst::Nop);
            } else if !self.has_moved(f, row) {
                edit::copy_insts(f, out, Run { first: row, len: 1 });
            }
        }
        let term = edit::copy_term(f, out, f.blocks[b.id as usize].term);
        build::end(out, b, term);
    }
}

/// Copies the row as it stands. The checks need each `Nop` in its place.
fn copy_row(f: &Func, out: &mut Func, row: u32)
    requires { Good f.now × Sized out.old × (row < f.now.ninsts) }
    ensures { Sized out.new × RowsGrew out.old out.new }
{
    if is_nop(&f.insts[row as usize]) {
        build::push(out, Inst::Nop);
    } else {
        edit::copy_insts(f, out, Run { first: row, len: 1 });
    }
}

fn is_load(inst: &Inst) -> bool {
    matches!(*inst, Inst::Load { .. })
}

fn parent(a: &Analyses, b: Label) -> Label {
    a.dom.idom[b.id as usize % BLOCKS]
}

/// A block dominates itself.
pub fn dominates(a: &Analyses, above: Label, below: Label) -> bool {
    let first = a.dom.first[above.id as usize % BLOCKS];
    let at = a.dom.first[below.id as usize % BLOCKS];
    first <= at && at - first < a.dom.size[above.id as usize % BLOCKS]
}

fn above_both(a: &Analyses, one: Label, other: Label) -> Label {
    let mut at = one;
    for counter in 0..BLOCKS {
        if dominates(a, at, other) {
            return at;
        }
        at = parent(a, at);
    }
    at
}

/// Whether the block goes somewhere else too. The way out of a loop runs once, so it does not
/// count.
fn has_other_way(f: &Func, a: &Analyses, b: Label, below: Label) -> bool
    requires { Good f.now × Analyzed a.now f.now }
{
    if b.id as usize >= f.nblocks {
        return false;
    }
    let term = &f.blocks[b.id as usize].term;
    for k in 0..edges(term) {
        let to = edge(f, term, k);
        let stays = match a.loops.innermost(b) {
            Within::Loop { head } => in_order(&a.graph, to) && a.loops.contains(&a.graph, head, to),
            Within::None => true,
        };
        if to.id != below.id && stays {
            return true;
        }
    }
    false
}

fn count_entries(f: &Func, entries: &mut [u32; BLOCKS])
    requires { Good f.now }
{
    for b in 0..f.nblocks {
        entries[b] = 0;
    }
    for b in 0..f.nblocks {
        count_edges(f, b, entries);
    }
}

fn count_edges(f: &Func, b: usize, entries: &mut [u32; BLOCKS])
    requires { Good f.now × (b < f.now.nblocks) }
{
    let term = &f.blocks[b].term;
    for k in 0..edges(term) {
        let to = edge(f, term, k).id as usize % BLOCKS;
        entries[to] = entries[to].saturating_add(1);
    }
}

/// The block just below `above` on the way to `goal`, if that is no more than `MAX_CLIMB` blocks
/// up.
fn child_towards(a: &Analyses, above: Label, goal: Label) -> Option<Label> {
    let mut at = goal;
    for counter in 0..MAX_CLIMB {
        let up = parent(a, at);
        if up.id == above.id {
            return Some(at);
        }
        at = up;
    }
    None
}

/// Writes the result to `spare`, and returns how many lines moved. The search expects SSA form, and
/// the check does not need it.
pub fn sink(f: &Func, spare: &mut Func, a: &Analyses, roles: &Roles, t: &mut Tables) -> usize
    requires { Good f.now × Sized spare.old × Analyzed a.now f.now }
    ensures { Sized spare.new }
{
    t.reset(f);
    let mut i = a.graph.norder;
    while i > 0 {
        i -= 1;
        let b = a.graph.order[i % BLOCKS];
        if (b.id as usize) < f.nblocks {
            t.place_block(f, a, roles, b);
        }
    }
    if t.plan.len == 0 {
        return 0;
    }
    t.note_stale(a);
    edit::begin(f, spare);
    edit::name_blocks(f, spare);
    for b in 0..f.nblocks {
        t.rebuild(f, spare, Label { id: b as u32 });
    }
    t.plan.len
}
