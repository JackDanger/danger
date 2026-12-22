// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words that a loop loads from addresses that stay.

ghost { from Rattle.mid.specs.TheConstants use INSTS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Checks.Versions use Few, Listed };
ghost { from RattleLemmas.Options use IfSome };

use crate::motion::versions::check::facts::is_beside;
use crate::motion::versions::search::blocks::{Blocks, has};
use ids::{Class, Run};
use machine::Width;
use mid::{Addr, Base, Func, Index, Inst, Operand, REGS, Reg};
use mid_func::operand::{same_addr, same_start};
use support::word;

pub const MAX_WORDS: usize = 12;

pub const MAX_GROUPS: usize = 6;

/// Bytes that lie farther apart than this are not taken as one range.
const MAX_SPAN: i64 = 4096;

#[derive(Clone, Copy)]
pub struct Word {
    pub w: Width,
    pub at: Addr,
    pub class: Class,
    /// The register that loads it first.
    pub own: Reg,
    /// How many loads of it the copy loses.
    loads: u32,
    pub is_stored: bool,
    /// Whether registers of two classes load it.
    is_mixed: bool,
}

/// Bytes from an address on.
#[derive(Clone, Copy)]
pub struct Range {
    pub at: Addr,
    pub len: u32,
}

#[derive(Drop)]
pub struct Words {
    pub of: [Word; MAX_WORDS],
    pub len: usize,
    /// The ranges that hold them.
    pub groups: [Range; MAX_GROUPS],
    pub ngroups: usize,
}

const NOWHERE: Addr = Addr {
    base: Base::Area,
    index: Index::None,
    disp: 0,
};

pub const NO_RANGE: Range = Range {
    at: NOWHERE,
    len: 0,
};

/// What the line writes to memory, if it is one range.
pub fn written(inst: &Inst) -> Option<Range> {
    match *inst {
        Inst::Store { w, addr, .. } => Some(Range {
            at: addr,
            len: word::bytes(w),
        }),
        Inst::Copy { dst, len, .. } => Some(Range { at: dst, len }),
        _ => None,
    }
}

/// Whether the line stores so many bits of a number or a general register.
fn stores_number(f: &Func, inst: &Inst, width: Width) -> bool {
    match *inst {
        Inst::Store { w, src, .. } if w == width => match src {
            Operand::Reg { reg } => f.classes[reg.id as usize % REGS] == Class::Int,
            Operand::Imm { .. } => true,
        },
        _ => false,
    }
}

fn is_whole(f: &Func, inst: &Inst, range: Range, word: Word) -> bool {
    stores_number(f, inst, word.w) && same_addr(range.at, word.at) && word.class == Class::Int
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Known {
    Read,
    /// Loaded into the register that holds it in place.
    Owned,
    Stored,
}

impl Range {
    /// The least range that holds both, if they are near.
    pub fn joined(self, other: Range) -> Option<Range> {
        if !same_start(self.at, other.at) {
            return None;
        }
        let (a, b) = (self.at.disp as i64, other.at.disp as i64);
        let low = a.min(b);
        let high = (a + self.len as i64).max(b + other.len as i64);
        if high - low > MAX_SPAN || high < low {
            return None;
        }
        let at = if a <= b { self.at } else { other.at };
        let len = (high - low) as u32;
        Some(Range { at, len })
    }
}

impl Words {
    pub fn new() -> Words
        ensures { Few result }
    {
        let word = Word {
            w: Width::W8,
            at: NOWHERE,
            class: Class::Int,
            own: Reg { id: 0 },
            loads: 0,
            is_stored: false,
            is_mixed: false,
        };
        Words {
            of: [word; MAX_WORDS],
            len: 0,
            groups: [NO_RANGE; MAX_GROUPS],
            ngroups: 0,
        }
    }

    pub fn at(&self, w: Width, at: Addr) -> Option<usize>
        requires { Few self.now }
        ensures { IfSome result λ k. k < self.now.len }
    {
        for k in 0..self.len {
            if self.of[k].w == w && same_addr(self.of[k].at, at) {
                return Some(k);
            }
        }
        None
    }

    /// The word that the line stores, so that a register can follow.
    pub fn stored_by(&self, f: &Func, inst: &Inst) -> Option<usize>
        requires { Few self.now }
        ensures { IfSome result λ k. k < self.now.len }
    {
        let range = written(inst)?;
        for k in 0..self.len {
            if is_whole(f, inst, range, self.of[k]) {
                return Some(k);
            }
        }
        None
    }

    /// Whether the register stays, or loads a word of the set.
    fn is_steady(&self, f: &Func, blocks: &Blocks, set: u32, r: Reg) -> bool
        requires { Good f.now × Listed f.now blocks.now × Few self.now }
    {
        for k in 0..self.len {
            if has(set, k) && self.of[k].own.id == r.id {
                return true;
            }
        }
        blocks.keep(f, r)
    }

    /// Whether the address stays where the words of the set do.
    fn rests_on(&self, f: &Func, blocks: &Blocks, set: u32, at: Addr) -> bool
        requires { Good f.now × Listed f.now blocks.now × Few self.now }
    {
        if let Base::Reg { reg } = at.base {
            if !self.is_steady(f, blocks, set, reg) {
                return false;
            }
        }
        match at.index {
            Index::Scaled { reg, .. } => self.is_steady(f, blocks, set, reg),
            Index::None => true,
        }
    }

    /// The words of the set whose addresses stay, or rest on earlier such words.
    pub fn rooted(&self, f: &Func, blocks: &Blocks, set: u32) -> u32
        requires { Good f.now × Listed f.now blocks.now × Few self.now }
    {
        let mut rooted = 0;
        for k in 0..self.len {
            if has(set, k) && self.rests_on(f, blocks, rooted, self.of[k].at) {
                rooted |= 1 << k;
            }
        }
        rooted
    }

    /// How many words lie at addresses that stay.
    pub fn first_roots(&self, f: &Func, blocks: &Blocks) -> usize
        requires { Good f.now × Listed f.now blocks.now × Few self.now }
    {
        let mut count = 0;
        for k in 0..self.len {
            count += blocks.keep_address(f, self.of[k].at) as usize;
        }
        count
    }

    pub fn stored(&self) -> u32
        requires { Few self.now }
    {
        let mut stored = 0;
        for k in 0..self.len {
            stored |= (self.of[k].is_stored as u32) << k;
        }
        stored
    }

    /// Whether a word of the set lies in the range's group.
    pub fn any_by(&self, set: u32, range: Range) -> bool
        requires { Few self.now }
    {
        for k in 0..self.len {
            if has(set, k) && same_start(self.of[k].at, range.at) {
                return true;
            }
        }
        false
    }

    fn note(&mut self, f: &Func, blocks: &Blocks, inst: &Inst, roots: u32)
        requires { Good f.now × Listed f.now blocks.now × Few self.old }
        ensures { Few self.new }
    {
        let Inst::Load { w, dst, addr: at } = *inst else {
            return;
        };
        let class = f.classes[dst.id as usize % REGS];
        if let Some(k) = self.at(w, at) {
            self.of[k].loads = self.of[k].loads.saturating_add(1);
            self.of[k].is_mixed |= self.of[k].class != class;
        } else if self.len < MAX_WORDS
            && matches!(class, Class::Int | Class::Float)
            && self.rests_on(f, blocks, roots, at)
        {
            self.of[self.len] = Word {
                w,
                at,
                class,
                own: dst,
                loads: 1,
                is_stored: false,
                is_mixed: false,
            };
            self.len += 1;
        }
    }

    fn note_all(&mut self, f: &Func, blocks: &Blocks, rows: Run, roots: u32)
        requires {
            Good f.now × Listed f.now blocks.now × Few self.old × (rows.first + rows.len ≤ INSTS)
        }
        ensures { Few self.new }
    {
        for row in rows.first..rows.first + rows.len {
            self.note(f, blocks, &f.insts[row as usize], roots);
        }
    }

    /// An address may rest on the words of `roots`.
    pub fn find(&mut self, f: &Func, blocks: &Blocks, roots: u32)
        requires { Good f.now × Listed f.now blocks.now }
        ensures { Few self.new }
    {
        self.len = 0;
        self.ngroups = 0;
        for k in 0..blocks.len {
            if has(blocks.copied, k) {
                self.note_all(f, blocks, blocks.rows(f, k), roots);
            }
        }
    }

    /// The words that the line writes whole, and those that it writes in a way that a register
    /// cannot follow.
    fn met_by(&self, f: &Func, inst: &Inst) -> (u32, u32)
        requires { Few self.now }
    {
        let Some(range) = written(inst) else {
            return (0, 0);
        };
        let (mut stored, mut spoiled) = (0, 0);
        for k in 0..self.len {
            let word = self.of[k];
            if is_whole(f, inst, range, word) {
                stored |= 1 << k;
            } else if range.len == 0
                || same_start(range.at, word.at) && !is_beside(range.at, range.len, word.w, word.at)
            {
                spoiled |= 1 << k;
            }
        }
        (stored, spoiled)
    }

    fn met_in(&self, f: &Func, rows: Run) -> (u32, u32)
        requires { Few self.now × (rows.first + rows.len ≤ INSTS) }
    {
        let (mut stored, mut spoiled) = (0, 0);
        for row in rows.first..rows.first + rows.len {
            let (whole, part) = self.met_by(f, &f.insts[row as usize]);
            stored |= whole;
            spoiled |= part;
        }
        (stored, spoiled)
    }

    /// Returns the words that are mixed.
    fn mark_stored(&mut self, stored: u32) -> u32
        requires { Few self.old }
        ensures { Few self.new }
    {
        let mut of = self.of;
        let mut mixed = 0;
        for k in 0..self.len {
            of[k].is_stored = has(stored, k);
            mixed |= (of[k].is_mixed as u32) << k;
        }
        self.of = of;
        mixed
    }

    /// Marks the words that the copy stores, and returns those that it cannot hold.
    pub fn spoiled(&mut self, f: &Func, blocks: &Blocks) -> u32
        requires { Good f.now × Listed f.now blocks.now × Few self.old }
        ensures { Few self.new }
    {
        let (mut stored, mut spoiled) = (0, 0);
        for k in 0..blocks.len {
            if has(blocks.copied, k) {
                let (whole, part) = self.met_in(f, blocks.rows(f, k));
                stored |= whole;
                spoiled |= part;
            }
        }
        spoiled | self.mark_stored(stored)
    }

    /// What is known after the rows, of what is known before them.
    pub fn known_after(&self, f: &Func, rows: Run, what: Known, before: u32) -> u32
        requires { Few self.now × (rows.first + rows.len ≤ INSTS) }
    {
        let mut known = before;
        for row in rows.first..rows.first + rows.len {
            let inst = &f.insts[row as usize];
            known = match what {
                Known::Read => self.read_past(inst, known),
                Known::Owned => self.owned_past(inst, known),
                Known::Stored => self.stored_past(f, inst, known),
            };
        }
        known
    }

    fn read_past(&self, inst: &Inst, known: u32) -> u32
        requires { Few self.now }
    {
        let found = match *inst {
            Inst::Call { .. } | Inst::Bulk { .. } => return 0,
            Inst::Load { w, addr, .. } => self.at(w, addr),
            Inst::Store { w, addr, .. } => self.at(w, addr),
            _ => None,
        };
        match found {
            Some(k) => known | 1 << k,
            None => known,
        }
    }

    fn owned_past(&self, inst: &Inst, known: u32) -> u32
        requires { Few self.now }
    {
        let Inst::Load { w, dst, addr } = *inst else {
            return known;
        };
        match self.at(w, addr) {
            Some(k) if self.of[k].own.id == dst.id => known | 1 << k,
            _ => known,
        }
    }

    fn stored_past(&self, f: &Func, inst: &Inst, known: u32) -> u32
        requires { Few self.now }
    {
        if let Inst::Call { .. } | Inst::Bulk { .. } = *inst {
            return 0;
        }
        let Some(range) = written(inst) else {
            return known;
        };
        let mut left = 0;
        for k in 0..self.len {
            let word = self.of[k];
            let is_clear = range.len > 0 && is_beside(range.at, range.len, word.w, word.at);
            if is_whole(f, inst, range, word) || is_clear && has(known, k) {
                left |= 1 << k;
            }
        }
        left
    }

    /// Keeps the words of the set.
    pub fn keep(&mut self, set: u32)
        requires { Few self.old }
        ensures { Few self.new }
    {
        let mut of = self.of;
        let mut kept = 0;
        for k in 0..self.len {
            if has(set, k) {
                of[kept] = self.of[k];
                kept += 1;
            }
        }
        self.of = of;
        self.len = kept;
    }

    /// Puts the range in a group. Returns whether there was room.
    fn add_range(&mut self, range: Range) -> bool
        requires { Few self.old }
        ensures { Few self.new × (self.new.len ≡ self.old.len) }
    {
        for g in 0..self.ngroups {
            if let Some(both) = self.groups[g].joined(range) {
                self.groups[g] = both;
                return true;
            }
        }
        if self.ngroups == MAX_GROUPS {
            return false;
        }
        self.groups[self.ngroups] = range;
        self.ngroups += 1;
        true
    }

    /// Groups the words, and drops those for which no group is left.
    pub fn group(&mut self)
        requires { Few self.old }
        ensures { Few self.new }
    {
        let mut grouped = 0;
        self.ngroups = 0;
        for k in 0..self.len {
            let range = Range {
                at: self.of[k].at,
                len: word::bytes(self.of[k].w),
            };
            if self.add_range(range) {
                grouped |= 1 << k;
            }
        }
        self.keep(grouped);
    }

    /// A load that goes saves one line, and a word that is stored too the wait for the store.
    pub fn gain(&self) -> u32
        requires { Few self.now }
    {
        let mut gain: u32 = 0;
        for k in 0..self.len {
            let wait = if self.of[k].is_stored { 2 } else { 0 };
            gain = gain.saturating_add(self.of[k].loads).saturating_add(wait);
        }
        gain
    }
}
