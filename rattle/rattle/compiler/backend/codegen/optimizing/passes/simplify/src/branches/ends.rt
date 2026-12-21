// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Blocks that call and never go on, as those of failed checks do, and that differ only in numbers.
//! Each keeps the moves that set those numbers, and jumps to one copy of the rest. It takes three
//! steps: an empty block takes the place of each, the numbers move there, and then the blocks
//! behind are twins.

mod shape;
pub mod write;

ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost { from Rattle.simplify.specs.Kept use Good, Kept as Kept_ };

use crate::branches::spans::same_code;
use crate::edit;
use crate::edit::Written;
use ids::{Label, MAX_WORDS, Run};
use mid::{BLOCKS, Func, INSTS, Inst, LISTS, MAX_GROWN_REGS, REGS, Reg, Term};
use mid_func::regs::{Regs, reads, term_reads};
use shape::{LINES, Shape, WORDS};

/// The most numbers in which the blocks of a group may differ, since each takes a register.
const MAX_DIFFERING: u32 = 6;

const GROUPS: usize = 256;

const BUCKETS: usize = 1024;

/// How many groups of its bucket a block is held against.
const MAX_TRIED: u32 = 8;

/// Blocks of one shape.
#[derive(Clone, Copy)]
pub struct Group {
    pub first: Label,
    pub size: u32,
    /// The numbers of the latest block, and how often each differed from the block's before.
    pub latest: [u64; WORDS],
    pub changes: [u32; WORDS],
    /// The group before it in its bucket.
    pub next: Option<u32>,
    /// The first of the registers for what the lines make, and then for the numbers.
    pub regs: Reg,
}

impl Group {
    fn pays(&self) -> bool {
        let mut differing = 0u32;
        for k in 0..WORDS {
            differing = differing.saturating_add((self.changes[k] != 0) as u32);
        }
        self.size >= 2 && differing <= MAX_DIFFERING
    }

    fn add(&mut self, shape: &Shape) {
        for k in 0..WORDS {
            let bits = shape.words[k].bits();
            if self.size > 0 && bits != self.latest[k] {
                self.changes[k] = self.changes[k].saturating_add(1);
            }
            self.latest[k] = bits;
        }
        self.size = self.size.saturating_add(1);
    }
}

#[derive(Drop)]
pub struct Tables {
    /// Some block reads the register before it writes it.
    pub crosses: [bool; REGS],
    /// The block that wrote the register last.
    pub writer: [Option<u32>; REGS],
    pub groups: [Group; GROUPS],
    pub ngroups: usize,
    pub buckets: [Option<u32>; BUCKETS],
    pub group_of: [Option<u32>; BLOCKS],
    /// Where the rows of the block went.
    pub behind: [Label; BLOCKS],
    /// The blocks before the first step.
    pub nblocks: usize,
}

impl Tables {
    fn note_reads(&mut self, list: &Regs, b: u32) {
        for k in 0..list.len {
            let row = list.regs[k % MAX_WORDS].id as usize % REGS;
            self.crosses[row] |= self.writer[row] != Some(b);
        }
    }

    fn note_writes(&mut self, f: &Func, inst: &Inst, b: u32) {
        match edit::written_by(inst) {
            Written::None => {}
            Written::One { dst } => self.writer[dst.id as usize % REGS] = Some(b),
            Written::Many { results } => {
                for k in 0..results.len {
                    let dst = f.results[results.first.wrapping_add(k) as usize % LISTS];
                    self.writer[dst.id as usize % REGS] = Some(b);
                }
            }
        }
    }

    fn note_rows(&mut self, f: &Func, rows: Run, list: &mut Regs, b: u32)
        requires { Good f.now × Within_ rows f.now.ninsts × Room_ list.old }
        ensures { Room_ list.new }
    {
        for row in rows.first..rows.first + rows.len {
            let inst = &f.insts[row as usize];
            reads(f, inst, list);
            self.note_reads(list, b);
            self.note_writes(f, inst, b);
        }
    }

    fn find_crossings(&mut self, f: &Func)
        requires { Good f.now }
    {
        for r in 0..f.nregs {
            self.crosses[r % REGS] = false;
            self.writer[r % REGS] = None;
        }
        let mut list = Regs::new();
        for b in 0..f.nblocks {
            self.note_rows(f, f.blocks[b].insts, &mut list, b as u32);
            term_reads(f, &f.blocks[b].term, &mut list);
            self.note_reads(&list, b as u32);
        }
    }

    fn find_group(&self, f: &Func, shape: &Shape, bucket: usize) -> Option<u32> {
        let mut link = self.buckets[bucket % BUCKETS];
        for counter in 0..MAX_TRIED {
            let group = &self.groups[link? as usize % GROUPS];
            if let Some(first) = Shape::of(f, &self.crosses, group.first.id as usize) {
                if first.is_like(shape) {
                    return link;
                }
            }
            link = group.next;
        }
        None
    }

    fn new_group(&mut self, first: Label, bucket: usize) -> Option<u32> {
        if self.ngroups >= GROUPS {
            return None;
        }
        let made = Some(self.ngroups as u32);
        self.groups[self.ngroups] = Group {
            first,
            size: 0,
            latest: [0; WORDS],
            changes: [0; WORDS],
            next: self.buckets[bucket % BUCKETS],
            regs: Reg { id: 0 },
        };
        self.ngroups += 1;
        self.buckets[bucket % BUCKETS] = made;
        made
    }

    /// Adds the block to the group of its shape.
    fn place(&mut self, f: &Func, block: Label) -> Option<u32> {
        let shape = Shape::of(f, &self.crosses, block.id as usize)?;
        let bucket = (shape.hash() % BUCKETS as u64) as usize;
        let g = match self.find_group(f, &shape, bucket) {
            Some(g) => g,
            None => self.new_group(block, bucket)?,
        };
        self.groups[g as usize % GROUPS].add(&shape);
        Some(g)
    }

    /// The block's group, if it is to be joined.
    fn group_at(&self, b: usize) -> Option<Group> {
        if b >= self.nblocks {
            return None;
        }
        let group = self.groups[self.group_of[b % BLOCKS]? as usize % GROUPS];
        if group.pays() { Some(group) } else { None }
    }

    fn some_group_pays(&self) -> bool {
        for g in 0..self.ngroups {
            if self.groups[g % GROUPS].pays() {
                return true;
            }
        }
        false
    }
}

/// How many blocks have rows and are stuck at their end.
fn count_ends(f: &Func) -> usize {
    let mut count = 0usize;
    for b in 0..f.nblocks {
        let block = &f.blocks[b % BLOCKS];
        if matches!(block.term, Term::Stuck) && block.insts.len > 0 {
            count = count.saturating_add(1);
        }
    }
    count
}

/// Whether there is room for a block and the moves before each end, and for each group's registers.
fn has_room(f: &Func, ends: usize) -> bool {
    let moves = ends.saturating_mul(MAX_DIFFERING as usize);
    f.nblocks.saturating_add(ends) <= BLOCKS
        && f.ninsts.saturating_add(moves) <= INSTS
        && f.nregs.saturating_add(GROUPS * (LINES + WORDS)) <= MAX_GROWN_REGS
}

/// Returns whether some blocks are worth joining, and the function has room for the steps.
pub fn search(f: &Func, t: &mut Tables) -> bool
    requires { Good f.now }
{
    let ends = count_ends(f);
    if ends < 2 || !has_room(f, ends) {
        return false;
    }
    t.find_crossings(f);
    for bucket in 0..BUCKETS {
        t.buckets[bucket] = None;
    }
    t.ngroups = 0;
    t.nblocks = f.nblocks;
    for b in 0..f.nblocks {
        t.group_of[b] = t.place(f, Label { id: b as u32 });
    }
    t.some_group_pays()
}

fn go_to_twin(f: &mut Func, b: usize, twin: Label)
    requires { Good f.old × (b < f.old.nblocks) }
    ensures { Kept_ f.old f.new × (f.new.nblocks ≡ f.old.nblocks) }
{
    let Term::Jump { to } = f.blocks[b].term else {
        return;
    };
    if twin.id == 0 || twin.id as usize >= f.nblocks {
        return;
    }
    if same_code(f, to, twin) {
        f.blocks[b].term = Term::Jump { to: twin };
    }
}

/// Sends each block that sets numbers to the first of the twins.
pub fn join(f: &mut Func, t: &Tables)
    requires { Good f.old }
    ensures { Kept_ f.old f.new }
{
    for b in 0..f.nblocks {
        if let Some(group) = t.group_at(b) {
            go_to_twin(f, b, t.behind[group.first.id as usize % BLOCKS]);
        }
    }
}
