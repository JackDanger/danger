// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Spill slots numbered apart. Some processors are slow when a slot is loaded soon after a store to
//! a word 1024 bytes off. So a slot moves away from such a word that is stored just before the slot
//! is loaded, or loaded just after it is stored. `check_alloc` runs after this search.

ghost { from Rattle.block_order.specs.Shape use row_of };
ghost { from Rattle.wide_low.specs.Edges use edge_count };
ghost { from Rattle.wide_low.specs.Grown use Sized };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };
ghost { from Rattle.x64_layout.specs.View use Shaped };

use crate::frame::Fitted;
use crate::{frame, shape};
use block_order::graph;
use ids::Signatures;
use low_func::regs::Locs;
use low_func::rename::Renaming;
use low_func::target::{Fold, Machine};
use low_func::{regs, rows};
use machine::{Reg, Width};
use support::{run, sort};
use wide_low::{BLOCKS, INSTS, Loc};
use wide_x64_low::{FIRST_VIRTUAL, Func, Inst};
use x64::{AluOp, Long, Mem, Op, RSP, Rm};
use x64_machine::X64;
use x64_support::imm_width;

/// A function with more slots keeps its numbers.
const SLOTS: usize = 256;

/// How many words 1024 bytes hold.
const KEYS: usize = 128;

/// An access names a row: a slot, a word of the area modulo `KEYS`, or one of the next two. This is
/// what a call stores.
const CALL: usize = SLOTS + KEYS;

/// Anything else.
const OTHER: usize = CALL + 1;

/// How many rows of `clashes` each slot has, which is more than `OTHER`.
const ROWS: usize = 512;

/// How many recent stores are considered.
const STORES: usize = 16;

/// The most words by which a frame may grow.
const MAX_SPARE: usize = 16;

/// How many words below its caller's frame a callee is taken to store.
const CALLEE_WORDS: usize = 16;

/// How many blocks are read past an edge that the first walk did not take.
const MAX_FOLLOWED: u32 = 4;

/// How many lines of each are read.
const MAX_LINES: u32 = 64;

/// How many lines of rare blocks one line of another block is worth.
const USUAL: u32 = 4;

const PLACES: usize = SLOTS + MAX_SPARE;

#[derive(Clone, Copy)]
pub struct Stored {
    pub row: u16,
    pub depth: u8,
}

/// The last stores, the newest at `at`.
#[derive(Clone, Copy)]
pub struct Recent {
    pub stores: [Stored; STORES],
    pub at: usize,
}

const NOTHING: Recent = Recent {
    stores: [Stored {
        row: OTHER as u16,
        depth: 0,
    }; STORES],
    at: 0,
};

impl Recent {
    fn push(&mut self, row: usize, depth: u8) {
        self.at = (self.at % STORES + 1) % STORES;
        self.stores[self.at] = Stored {
            row: (row % ROWS) as u16,
            depth,
        };
    }
}

#[derive(Drop)]
pub struct Scratch {
    /// How often each slot would clash with each row, if their distances agreed.
    pub clashes: [u32; SLOTS * ROWS],
    pub exits: [Recent; BLOCKS],
    /// The block from which the first walk enters each block.
    pub entered: [Option<u32>; BLOCKS],
    /// The row of the slot that lies at each place.
    pub holders: [u16; PLACES],
    pub places: [u16; SLOTS],
    pub costs: [u64; SLOTS],
    pub locs: Locs,
}

fn area_row(mem: Mem) -> usize {
    match mem {
        Mem::Base { base, disp } if base.n == RSP.n && disp >= 0 && disp % 8 == 0 => {
            SLOTS + disp as usize / 8 % KEYS
        }
        _ => OTHER,
    }
}

/// The row of an operand in memory.
fn row_of(rm: Rm) -> Option<usize> {
    match rm {
        Rm::Mem { mem } => Some(area_row(mem)),
        Rm::Reg { reg } if reg.n >= FIRST_VIRTUAL => Some((reg.n - FIRST_VIRTUAL) as usize % SLOTS),
        Rm::Reg { .. } => None,
    }
}

fn row_at(loc: Loc) -> Option<usize> {
    match loc {
        Loc::Gpr { reg } => row_of(Rm::Reg { reg }),
        Loc::Out { nth } => Some(SLOTS + nth as usize % KEYS),
        Loc::Xmm { xmm } if xmm.n < FIRST_VIRTUAL => None,
        Loc::Xmm { .. } | Loc::In { .. } => Some(OTHER),
    }
}

/// Narrower accesses don't count.
fn if_wide(w: Width, row: usize) -> usize {
    match w {
        Width::W32 | Width::W64 => row,
        Width::W8 | Width::W16 => OTHER,
    }
}

impl Scratch {
    fn note(&mut self, slot: usize, row: usize, weight: u32) {
        if slot < SLOTS && row < OTHER {
            let at = slot * ROWS + row;
            self.clashes[at] = self.clashes[at].saturating_add(weight);
        }
    }

    fn load(&mut self, recent: &Recent, row: Option<usize>, depth: u8) {
        let Some(loaded) = row else {
            return;
        };
        if loaded == OTHER {
            return;
        }
        for age in 0..STORES {
            let stored = recent.stores[(recent.at % STORES + STORES - age) % STORES];
            if stored.row as usize == loaded {
                return;
            }
            let weight = 2 << (3 * graph::heat(stored.depth.min(depth)).min(6) as u32);
            self.note(loaded, stored.row as usize, weight);
            self.note(stored.row as usize, loaded, weight);
        }
    }

    fn change(&mut self, recent: &mut Recent, w: Width, dst: Rm, depth: u8) {
        if let Some(row) = row_of(dst) {
            self.load(recent, Some(if_wide(w, row)), depth);
            recent.push(if_wide(w, row), depth);
        }
    }

    fn op(&mut self, recent: &mut Recent, op: Op, depth: u8) {
        match op {
            Op::Mov { src, .. } | Op::Cmov { src, .. } => self.load(recent, row_of(src), depth),
            Op::Const { dst, .. } => {
                if let Some(row) = row_of(Rm::Reg { reg: dst }) {
                    recent.push(row, depth);
                }
            }
            Op::AluTo { op, w, dst, .. } if op != AluOp::Cmp => self.change(recent, w, dst, depth),
            Op::AluImm { op, dst, imm } if op != AluOp::Cmp => {
                self.change(recent, imm_width(imm), dst, depth);
            }
            Op::Unary { w, dst, .. } => self.change(recent, w, dst, depth),
            Op::Shift { dst, .. } | Op::ShiftCl { dst, .. } => {
                self.change(recent, Width::W64, dst, depth);
            }
            Op::Store { w, dst, .. } => recent.push(if_wide(w, area_row(dst)), depth),
            Op::StoreImm { dst, imm } => {
                recent.push(if_wide(imm_width(imm), area_row(dst)), depth);
            }
            Op::Set { dst, .. } => self.change(recent, Width::W8, dst, depth),
            Op::FloatStore { .. }
            | Op::VecStore { .. }
            | Op::Long {
                op: Long::Store { .. },
            } => recent.push(OTHER, depth),
            _ => {}
        }
    }

    #[inline(always)]
    fn walk(&mut self, f: &Func, recent: &mut Recent, b: usize, most: u32)
        requires { Sized f.now × (b < BLOCKS) }
    {
        let block = f.blocks[b];
        if !run::within(block.insts, INSTS) {
            return;
        }
        for k in 0..block.insts.len.min(most) {
            match f.insts[(block.insts.first + k) as usize] {
                Inst::Move { dst, src } => {
                    self.load(recent, row_at(src), block.depth);
                    if let Some(row) = row_at(dst) {
                        recent.push(row, block.depth);
                    }
                }
                Inst::Call { .. } => {
                    recent.push(CALL, block.depth);
                    recent.push(OTHER, block.depth);
                }
                Inst::Op { op } => self.op(recent, op, block.depth),
                Inst::Nop | Inst::Havoc { .. } | Inst::Address { .. } => {}
            }
        }
    }

    /// A block is entered from the last of the deepest blocks before it that lead to it.
    fn walk_forward(&mut self, f: &Func)
        requires { Shaped f.now × (f.now.nblocks ≤ BLOCKS) }
    {
        for b in 0..f.nblocks {
            let mut recent = match self.entered[b] {
                Some(from) => self.exits[from as usize % BLOCKS],
                None => NOTHING,
            };
            self.walk(f, &mut recent, b, u32::MAX);
            self.exits[b] = recent;
            let depth = f.blocks[b].depth;
            for k in 0..edges_of(f, b) {
                let to = edge_to(f, b, k);
                let is_deeper = match self.entered[to] {
                    Some(from) => f.blocks[from as usize % BLOCKS].depth <= depth,
                    None => true,
                };
                if to > b && is_deeper {
                    self.entered[to] = Some(b as u32);
                }
            }
        }
    }

    fn follow(&mut self, f: &Func, from: usize, to: usize)
        requires { Shaped f.now × (from < BLOCKS) }
    {
        let mut recent = self.exits[from];
        let mut next = Some(to);
        for counter in 0..MAX_FOLLOWED {
            if let Some(at) = next {
                if at < f.nblocks {
                    self.walk(f, &mut recent, at, MAX_LINES);
                    next = likely_after(f, at);
                }
            }
        }
    }

    fn walk_other_edges(&mut self, f: &Func)
        requires { Shaped f.now × (f.now.nblocks ≤ BLOCKS) }
    {
        for b in 0..f.nblocks {
            for k in 0..edges_of(f, b) {
                let to = edge_to(f, b, k);
                if self.entered[to] != Some(b as u32) {
                    self.follow(f, b, to);
                }
            }
        }
    }

    /// What the slot would cost at the place, where place 0 is word `first` of the frame.
    fn cost(&self, slot: usize, first: u32, place: usize) -> u64
        requires { place < 272 }
    {
        let rows = slot % SLOTS * ROWS;
        let word = first as usize + place;
        let key = word % KEYS;
        let mut sum: u64 = 0;
        if word >= KEYS {
            sum = self.clashes[rows + SLOTS + key] as u64;
        }
        if key == KEYS - 1 {
            sum = sum.saturating_add(self.clashes[rows + CALL] as u64);
        } else if key >= KEYS - CALLEE_WORDS {
            sum = sum.saturating_add(self.clashes[rows + CALL] as u64 / 2);
        }
        let mut other = place % KEYS;
        while other < PLACES {
            if other != place {
                let row = self.holders[other] as usize % ROWS;
                sum = sum.saturating_add(self.clashes[rows + row] as u64);
            }
            other += KEYS;
        }
        sum
    }

    fn dearest(&self, nslots: usize) -> Option<usize>
        requires { nslots ≤ 256 }
    {
        let mut found = None;
        let mut most = 0;
        for slot in 0..nslots {
            if self.costs[slot] > most {
                most = self.costs[slot];
                found = Some(slot);
            }
        }
        found
    }

    /// Moves the slot to the first of the cheapest free places.
    fn shift(&mut self, slot: usize, first: u32, nslots: usize)
        requires { (slot < 256) × (nslots ≤ 256) }
    {
        let from = self.places[slot] as usize % PLACES;
        let mut best = from;
        let mut least = self.cost(slot, first, from);
        let mut place = 0;
        while place < nslots + MAX_SPARE && least > 0 {
            if self.holders[place] as usize == OTHER {
                let cost = self.cost(slot, first, place);
                if cost < least {
                    least = cost;
                    best = place;
                }
            }
            place += 1;
        }
        self.holders[from] = OTHER as u16;
        self.holders[best] = slot as u16;
        self.places[slot] = best as u16;
    }

    /// Returns one past the last place in use.
    fn choose(&mut self, first: u32, nslots: usize) -> u32
        requires { nslots ≤ 256 }
    {
        for slot in 0..nslots {
            self.costs[slot] = self.cost(slot, first, slot);
        }
        for counter in 0..nslots {
            if let Some(found) = self.dearest(nslots) {
                let slot = found % SLOTS;
                self.costs[slot] = 0;
                self.shift(slot, first, nslots);
            }
        }
        let mut end = 0;
        for slot in 0..nslots {
            end = end.max(self.places[slot] as u32 + 1);
        }
        end
    }

    fn clear(&mut self, nslots: usize, nblocks: usize)
        requires { (nslots ≤ 256) × (nblocks ≤ BLOCKS) }
    {
        for row in 0..nslots * ROWS {
            self.clashes[row] = 0;
        }
        for place in 0..PLACES {
            self.holders[place] = if place < nslots { place } else { OTHER } as u16;
        }
        for slot in 0..nslots {
            self.places[slot] = slot as u16;
        }
        for b in 0..nblocks {
            self.entered[b] = None;
        }
    }

    fn moved(&self, loc: Loc) -> Loc {
        match loc {
            Loc::Gpr { reg } if reg.n >= FIRST_VIRTUAL => {
                let place = self.places[(reg.n - FIRST_VIRTUAL) as usize % SLOTS];
                let n = FIRST_VIRTUAL + place as u32;
                Loc::Gpr { reg: Reg { n } }
            }
            _ => loc,
        }
    }

    /// A slot stands only at the operand that folds.
    fn renamed(&self, inst: Inst) -> Inst {
        match inst {
            Inst::Move { dst, src } => Inst::Move {
                dst: self.moved(dst),
                src: self.moved(src),
            },
            Inst::Havoc { dst } => Inst::Havoc {
                dst: self.moved(dst),
            },
            Inst::Op { op } => match X64::fold(op) {
                Fold::Read { loc } | Fold::Written { loc } => {
                    let mut names = Renaming::new();
                    names.add(loc, self.moved(loc));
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

pub(crate) fn edges_of(f: &Func, b: usize) -> u32
    requires { Sized f.now × (b < BLOCKS) }
    ensures { result ≡ edge_count (row_of f.now b).term }
{
    regs::edges(&rows::block(f, b).term)
}

/// The row of the block's `k`th successor.
fn edge_to(f: &Func, b: usize, k: u32) -> usize
    requires { Shaped f.now × (b < f.now.nblocks) × (k < edge_count (row_of f.now b).term) }
    ensures { result < BLOCKS }
{
    regs::edge(f, &rows::block(f, b).term, k).id as usize % BLOCKS
}

/// The deeper of a block's successors, or else the earlier.
fn likely_after(f: &Func, b: usize) -> Option<usize>
    requires { Shaped f.now × (b < f.now.nblocks) }
{
    let edges = edges_of(f, b);
    if edges == 0 {
        return None;
    }
    let one = edge_to(f, b, 0);
    if edges != 2 {
        return Some(one);
    }
    let other = edge_to(f, b, 1);
    let (here, there) = (f.blocks[one].depth, f.blocks[other].depth);
    if there > here || (there == here && other < one) {
        Some(other)
    } else {
        Some(one)
    }
}

/// How much a line counts, where bytes of code that runs are to be saved. After allocation only a
/// rare block outside loops has depth 0.
pub(crate) fn weight(depth: u8) -> u32 {
    if depth == 0 { 1 } else { USUAL }
}

/// The places that may be cells: both of a move's, and the operand that folds.
pub(crate) fn may_be_cells(inst: Inst) -> [Loc; 2] {
    let none = Loc::Gpr { reg: RSP };
    match inst {
        Inst::Move { dst, src } => [dst, src],
        Inst::Op { op } => match X64::fold(op) {
            Fold::Read { loc } | Fold::Written { loc } => [loc, none],
            Fold::None => [none, none],
        },
        _ => [none, none],
    }
}

impl Scratch {
    fn count(&mut self, loc: Loc, weight: u32) {
        match row_at(loc) {
            Some(slot) if slot < SLOTS => {
                self.costs[slot] = self.costs[slot].saturating_add(weight as u64);
            }
            _ => {}
        }
    }

    fn count_uses(&mut self, f: &Func, b: usize)
        requires { Sized f.now × (b < BLOCKS) }
    {
        let block = f.blocks[b];
        if !run::within(block.insts, INSTS) {
            return;
        }
        for k in 0..block.insts.len {
            let [one, other] = may_be_cells(f.insts[(block.insts.first + k) as usize]);
            self.count(one, weight(block.depth));
            self.count(other, weight(block.depth));
        }
    }

    fn rename(&self, f: &mut Func)
        requires { Sized f.old }
        ensures { Sized f.new }
    {
        for k in 0..f.ninsts {
            f.insts[k] = self.renamed(f.insts[k]);
        }
    }
}

/// Numbers the slots by how many lines name them, the most first, so that a byte holds the
/// distance to those.
pub fn by_use(f: &mut Func, s: &mut Scratch)
    requires { Sized f.old }
    ensures { Sized f.new }
{
    let nslots = f.nregs.saturating_sub(FIRST_VIRTUAL) as usize;
    if nslots < 2 || nslots > SLOTS {
        return;
    }
    for slot in 0..nslots {
        s.costs[slot] = 0;
    }
    for b in 0..f.nblocks {
        s.count_uses(f, b);
    }
    // A key has its slot in the low byte.
    for slot in 0..nslots {
        s.costs[slot] = !s.costs[slot] << 8 | slot as u64;
    }
    sort::sort(&mut s.costs[..nslots]);
    for place in 0..nslots {
        s.places[(s.costs[place] & 0xff) as usize] = place as u16;
    }
    s.rename(f);
}

pub fn spread(f: &mut Func, sigs: &Signatures, s: &mut Scratch)
    requires { Sized f.old }
    ensures { Sized f.new }
{
    let nslots = f.nregs.saturating_sub(FIRST_VIRTUAL) as usize;
    if nslots == 0 || nslots > SLOTS || f.nblocks > BLOCKS || f.nxmms < FIRST_VIRTUAL {
        return;
    }
    if !shape::own_fits(f, sigs) {
        return;
    }
    let incoming = ids_func::stack_words(sigs, sigs.of[f.id.id as usize].params);
    let Fitted::Frame { frame } = frame::fit(f, incoming) else {
        return;
    };
    if (frame.top as usize) < 8 * (KEYS - CALLEE_WORDS) {
        return;
    }
    if !shape::fits(f, sigs, &mut s.locs) {
        return;
    }
    s.clear(nslots, f.nblocks);
    s.walk_forward(f);
    s.walk_other_edges(f);
    let end = s.choose(frame.cells / 8, nslots);
    f.nregs = FIRST_VIRTUAL.saturating_add(end);
    s.rename(f);
}
