// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives a vector register to a word that is only moved, loaded and stored between lines on lanes
//! or floats, as the words of a small array are. A class is no part of a function's meaning.

ghost { from Rattle.mid.specs.Shape use Below as Below_, base_regs, index_regs };
ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_, ids_of };
ghost { from Rattle.simplify.specs.Classes use Reclassed, Tied };
ghost { from Rattle.simplify.specs.Kept use Good };

use ids::Class;
use machine::Width;
use mid::{Addr, Base, Func, Index, Inst, Operand, REGS, Reg};
use mid_flow::loops::Loops;
use mid_func::operand::same_addr;
use mid_func::regs::{Regs, reads, term_reads, writes};

/// How many rows before a load are read for the store of what it loads.
const MAX_BEHIND: usize = 48;

#[derive(Drop)]
pub struct Tables {
    /// The word has to keep its class.
    pub stays: [bool; REGS],
    /// The words that moves tie together, as a forest.
    pub parents: [u32; REGS],
    /// At a root, how many moves between the two kinds of register its tree would save.
    pub gains: [i64; REGS],
}

fn works_on_floats(f: &Func) -> bool
    requires { Good f.now }
{
    for row in 0..f.ninsts {
        if let Inst::Lanes { .. } | Inst::Block { .. } | Inst::FloatBin { .. } = f.insts[row] {
            return true;
        }
    }
    false
}

/// How often a row at this depth in loops is taken to run.
fn weight(depth: u8) -> i64 {
    match depth {
        0 => 1,
        1 => 8,
        2 => 64,
        _ => 512,
    }
}

fn is_general(f: &Func, r: Reg) -> bool
    requires { Good f.now × (r.id < f.now.nregs) }
{
    f.classes[r.id as usize] == Class::Int
}

/// Whether the row stores a word of a vector register.
fn stores_lanes(f: &Func, row: usize) -> bool
    requires { Good f.now × (row < f.now.ninsts) }
{
    match f.insts[row] {
        Inst::Store {
            w: Width::W64,
            src: Operand::Reg { reg },
            ..
        } => !is_general(f, reg),
        _ => false,
    }
}

/// Whether the last row that stores there, shortly before, stores such a word. A walk writes a
/// block's rows after those of the blocks above it.
fn follows_lanes(f: &Func, row: usize, at: Addr) -> bool
    requires { Good f.now × (row < f.now.ninsts) }
{
    let mut back = row;
    while back > row.saturating_sub(MAX_BEHIND) {
        back -= 1;
        if let Inst::Store { addr, .. } = f.insts[back] {
            if same_addr(addr, at) {
                return stores_lanes(f, back);
            }
        }
    }
    false
}

fn keep_listed(list: &Regs, stays: &mut [bool; REGS])
    requires { Room_ list.now × Below_ REGS (ids_of list.now) }
{
    for k in 0..list.len {
        stays[list.regs[k].id as usize] = true;
    }
}

fn keep_address(addr: Addr, stays: &mut [bool; REGS])
    requires { Below_ REGS (base_regs addr.base) × Below_ REGS (index_regs addr.index) }
{
    if let Base::Reg { reg } = addr.base {
        stays[reg.id as usize] = true;
    }
    if let Index::Scaled { reg, .. } = addr.index {
        stays[reg.id as usize] = true;
    }
}

/// Keeps what the row reads or writes as a number or an address.
fn keep_row(f: &Func, row: usize, stays: &mut [bool; REGS], list: &mut Regs)
    requires { Good f.now × (row < f.now.ninsts) × Room_ list.old }
    ensures { Room_ list.new }
{
    match f.insts[row] {
        Inst::Move { .. } | Inst::Havoc { .. } | Inst::Nop => {}
        Inst::Load {
            w: Width::W64,
            addr,
            ..
        } => keep_address(addr, stays),
        Inst::Store {
            w: Width::W64,
            addr,
            ..
        } => keep_address(addr, stays),
        _ => keep_all(f, row, stays, list),
    }
}

fn keep_all(f: &Func, row: usize, stays: &mut [bool; REGS], list: &mut Regs)
    requires { Good f.now × (row < f.now.ninsts) × Room_ list.old }
    ensures { Room_ list.new }
{
    reads(f, &f.insts[row], list);
    keep_listed(list, stays);
    writes(f, &f.insts[row], list);
    keep_listed(list, stays);
}

fn keep_numbers(f: &Func, stays: &mut [bool; REGS])
    requires { Good f.now }
{
    'parameters: for k in 0..f.params.len {
        stays[f.results[(f.params.first + k) as usize].id as usize] = true;
    }
    let mut list = Regs::new();
    'rows: for row in 0..f.ninsts {
        keep_row(f, row, stays, &mut list);
    }
    'ends: for b in 0..f.nblocks {
        term_reads(f, &f.blocks[b].term, &mut list);
        keep_listed(&list, stays);
    }
}

impl Tables {
    fn reset(&mut self, f: &Func)
        requires { Good f.now }
        ensures { Tied f.now.nregs self.new.parents }
    {
        for r in 0..f.nregs {
            self.stays[r] = f.classes[r] != Class::Int;
            self.parents[r] = r as u32;
            self.gains[r] = 0;
        }
    }

    /// The walk points each word that it stops at two steps up, so that long chains get short.
    fn root(&mut self, f: &Func, r: u32) -> u32
        requires { Good f.now × Tied f.now.nregs self.old.parents × (r < f.now.nregs) }
        ensures { Tied f.now.nregs self.new.parents × (result < f.now.nregs) }
    {
        let mut at = r;
        for counter in 0..f.nregs {
            let parent = self.parents[at as usize];
            if parent == at {
                return at;
            }
            let next = self.parents[parent as usize];
            self.parents[at as usize] = next;
            at = next;
        }
        at
    }

    fn gain(&mut self, f: &Func, r: u32, by: i64)
        requires { Good f.now × Tied f.now.nregs self.old.parents × (r < f.now.nregs) }
        ensures { Tied f.now.nregs self.new.parents }
    {
        let root = self.root(f, r) as usize;
        self.gains[root] = self.gains[root].saturating_add(by);
    }

    fn tie(&mut self, f: &Func, a: Reg, b: Reg)
        requires {
            Good f.now
            × Tied f.now.nregs self.old.parents
            × (a.id < f.now.nregs)
            × (b.id < f.now.nregs)
        }
        ensures { Tied f.now.nregs self.new.parents }
    {
        let lower = self.root(f, a.id);
        let upper = self.root(f, b.id);
        if lower != upper {
            self.parents[lower as usize] = upper;
            self.gain(f, upper, self.gains[lower as usize]);
        }
    }

    /// A move to or from a word that stays is saved if that is in a vector register, and else it
    /// comes to cross.
    fn weigh_move(&mut self, f: &Func, a: Reg, b: Reg, depth: u8)
        requires {
            Good f.now
            × Tied f.now.nregs self.old.parents
            × (a.id < f.now.nregs)
            × (b.id < f.now.nregs)
        }
        ensures { Tied f.now.nregs self.new.parents }
    {
        let (a_stays, b_stays) = (self.stays[a.id as usize], self.stays[b.id as usize]);
        if !a_stays && !b_stays {
            return self.tie(f, a, b);
        }
        let crosses = is_general(f, a) != is_general(f, b);
        let by = weight(depth).saturating_mul(if crosses { 1 } else { -1 });
        self.gain(f, a.id, by);
        self.gain(f, b.id, by);
    }

    fn weigh_row(&mut self, f: &Func, row: usize, depth: u8)
        requires { Good f.now × Tied f.now.nregs self.old.parents × (row < f.now.ninsts) }
        ensures { Tied f.now.nregs self.new.parents }
    {
        match f.insts[row] {
            Inst::Move {
                dst,
                src: Operand::Reg { reg },
            } => self.weigh_move(f, dst, reg, depth),
            Inst::Load { dst, addr, .. } => {
                if !self.stays[dst.id as usize] && follows_lanes(f, row, addr) {
                    self.gain(f, dst.id, weight(depth));
                }
            }
            _ => {}
        }
    }

    fn weigh(&mut self, f: &Func, loops: &Loops)
        requires { Good f.now × Tied f.now.nregs self.old.parents }
        ensures { Tied f.now.nregs self.new.parents }
    {
        for b in 0..f.nblocks {
            let insts = f.blocks[b].insts;
            for row in insts.first..insts.first + insts.len {
                self.weigh_row(f, row as usize, loops.depth[b]);
            }
        }
    }

    /// Marks as staying each word whose tree gains nothing. Returns whether any other is left.
    fn choose(&mut self, f: &Func) -> bool
        requires { Good f.now × Tied f.now.nregs self.old.parents }
    {
        let mut any = false;
        for r in 0..f.nregs {
            let root = self.root(f, r as u32);
            self.stays[r] |= self.gains[root as usize] <= 0;
            any |= !self.stays[r];
        }
        any
    }
}

/// Returns whether a register changed its class.
pub fn keep_in_lanes(f: &mut Func, loops: &Loops, t: &mut Tables) -> bool
    requires { Good f.old }
    ensures { Reclassed f.old f.new }
{
    if !works_on_floats(f) {
        return false;
    }
    t.reset(f);
    keep_numbers(f, &mut t.stays);
    t.weigh(f, loops);
    if !t.choose(f) {
        return false;
    }
    for r in 0..f.nregs {
        if !t.stays[r] {
            f.classes[r] = Class::Float;
        }
    }
    true
}
