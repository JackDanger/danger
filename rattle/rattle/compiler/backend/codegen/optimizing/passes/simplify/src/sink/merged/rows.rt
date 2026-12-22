// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words of 64 bits that go through like lines four abreast, as the rows of a set of bits do. Each
//! is a group of its own, and the four of a row are neighbors among the groups.

ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::analyses::Analyses;
use crate::sink::merged::facts::LANES;
use crate::sink::merged::search::around;
use crate::sink::merged::shapes::Shape;
use crate::sink::merged::shares::{Lane, is_past, lane_of};
use crate::sink::merged::{GROUPS, NONE, Tables, dst_of, end_of, line, list_end, list_reads};
use ids::{Class, Run};
use machine::Width;
use mid::{Addr, Base, BinOp, Func, INSTS, Index, Inst, LaneOp, LaneSet, Operand, REGS, Reg};
use mid_func::lanes;
use mid_func::operand::{imm, is_imm, reg, same, same_addr};
use mid_func::regs::Regs;

/// The words of a row.
pub const ROW: usize = 4;

/// How many rows after a load its first reader may stand.
const SOON: u32 = 24;

/// Among how many loads the one of the word below is sought.
const RECENT: usize = 6;

const ROUNDS: u32 = 8;

/// Through how many blocks moves are followed to the line that works on a number.
const MOVES: u32 = 3;

type Row = [Operand; ROW];

fn loaded_word(f: &Func, inst: Inst) -> Option<(Reg, Addr)> {
    match inst {
        Inst::Load {
            w: Width::W64,
            dst,
            addr,
        } if f.classes[dst.id as usize % REGS] == Class::Int => Some((dst, addr)),
        _ => None,
    }
}

/// What the first line after the row does that works on the word.
fn work_on(f: &Func, row: u32, word: Reg) -> Option<LaneOp> {
    for next in row..row.saturating_add(SOON) {
        match lane_of(line(f, next), Width::W64) {
            Lane::Both(op, a, b) if same(a, reg(word)) || same(b, reg(word)) => return Some(op),
            Lane::Count(op, a, _) if same(a, reg(word)) => return Some(LaneOp::Vector { op }),
            _ => {}
        }
    }
    None
}

/// A load, and how many neighbors below it were loaded for like lines.
#[derive(Clone, Copy)]
struct Link {
    row: u32,
    word: Reg,
    addr: Addr,
    before: usize,
}

fn are_alike(f: &Func, a: Link, b: Link) -> bool {
    match (work_on(f, a.row, a.word), work_on(f, b.row, b.word)) {
        (Some(op), Some(other)) => {
            lanes::same(op, other) && !lanes::same(op, LaneOp::Each { op: BinOp::Mul })
        }
        _ => false,
    }
}

/// Whether the lines load that many neighboring words for like lines.
pub fn loads_words(f: &Func, lines: Run, words: usize) -> bool {
    let mut recent: [Option<Link>; RECENT] = [None; RECENT];
    let mut next = 0usize;
    for row in lines.first..end_of(lines) {
        if let Some((word, addr)) = loaded_word(f, line(f, row)) {
            let mut new = Link {
                row,
                word,
                addr,
                before: 0,
            };
            for k in 0..RECENT {
                if let Some(link) = recent[k]
                    && is_past(link.addr, addr, 8)
                    && are_alike(f, link, new)
                {
                    new.before = link.before.saturating_add(1);
                }
            }
            if new.before.saturating_add(1) >= words {
                return true;
            }
            recent[next % RECENT] = Some(new);
            next = next.wrapping_add(1);
        }
    }
    false
}

pub fn has_row(f: &Func) -> bool {
    let len = f.ninsts.min(INSTS) as u32;
    loads_words(f, Run { first: 0, len }, ROW)
}

fn are_distinct(row: &Row) -> bool {
    for k in 0..ROW {
        for earlier in 0..k {
            if same(row[earlier % ROW], row[k]) {
                return false;
            }
        }
    }
    true
}

impl Tables {
    /// The first group of the row that the group is in.
    pub fn row_of(&self, g: u16) -> u16 {
        g.wrapping_sub(self.groups[g as usize % GROUPS].place as u16)
    }

    fn is_free(&self, a: Operand) -> bool {
        match a {
            Operand::Reg { reg } => {
                let id = reg.id as usize % REGS;
                self.group[id] == NONE && !self.is_param[id]
            }
            Operand::Imm { .. } => false,
        }
    }

    fn form_row(&mut self, row: &Row) -> bool {
        let has_room = self.ngroups < GROUPS - ROW;
        if !has_room || !are_distinct(row) || !row.iter().all(|&a| self.is_free(a)) {
            return false;
        }
        for k in 0..ROW {
            self.form(&[row[k]; LANES], Width::W64, k as u8);
        }
        true
    }

    /// The free word that is loaded that far from the address for such a line.
    fn loaded_past(&self, f: &Func, near: Run, like: (Addr, LaneOp), bytes: u64) -> Operand {
        for row in near.first..end_of(near) {
            if let Some((word, other)) = loaded_word(f, line(f, row))
                && is_past(like.0, other, bytes)
                && self.is_free(reg(word))
                && let Some(op) = work_on(f, row, word)
                && lanes::same(op, like.1)
            {
                return reg(word);
            }
        }
        imm(0)
    }

    /// Starts a row at the load, unless the word before it is yet to start one.
    pub fn seed_row(&mut self, f: &Func, set: &LaneSet, near: Run, at: u32) {
        let (true, Some((word, addr))) = (self.has_rows, loaded_word(f, line(f, at))) else {
            return;
        };
        let Some(op) = work_on(f, at, word) else {
            return;
        };
        if !lanes::has(set, op, Width::W64)
            || !is_imm(self.loaded_past(f, near, (addr, op), 0u64.wrapping_sub(8)))
        {
            return;
        }
        let mut row = [reg(word); ROW];
        for k in 1..ROW {
            row[k] = self.loaded_past(f, near, (addr, op), 8 * k as u64);
        }
        self.form_row(&row);
    }

    /// Forms the row of the lines that do to the row of `g` what `inst` does to its first word.
    pub fn grow_row(
        &mut self,
        f: &Func,
        set: &LaneSet,
        near: Run,
        inst: Inst,
        g: u16,
        left: bool,
    ) -> bool {
        let first = lane_of(inst, Width::W64);
        let is_had = match first {
            Lane::Both(op, ..) => lanes::has(set, op, Width::W64),
            Lane::Count(op, ..) => lanes::has(set, LaneOp::Vector { op }, Width::W64),
            Lane::Move(_) => true,
            _ => false,
        };
        let Some(dst) = dst_of(&inst) else {
            return false;
        };
        if !is_had || self.row_of(g) != g {
            return false;
        }
        let mut row = [reg(dst); ROW];
        for k in 1..ROW {
            row[k] = self.like_line(f, near, first, g.wrapping_add(k as u16), 0, left);
        }
        self.form_row(&row)
    }

    /// A row goes as one.
    pub fn drop_group(&mut self, g: u16) {
        if self.groups[g as usize % GROUPS].w != Width::W64 {
            return self.drop_one(g);
        }
        for k in 0..ROW {
            self.drop_one(self.row_of(g).wrapping_add(k as u16));
        }
    }

    /// A word that no row holds is spread over one, or comes to it alone.
    pub fn cost_in_row(&mut self, g: u16, part: Operand) -> i64 {
        let Operand::Reg { reg } = part else {
            return 0;
        };
        let (own, from) = (self.groups[g as usize % GROUPS], self.group_of(part));
        if from != NONE {
            let other = self.groups[from as usize % GROUPS];
            if other.w != own.w || other.place != own.place {
                self.bar(g);
            }
            return 0;
        }
        let is_spread = self.uses[reg.id as usize % REGS] as usize >= ROW;
        if !is_spread {
            2
        } else {
            !self.is_from_outside(part) as i64
        }
    }

    /// Whether a store of the word alone may be near, for which the load of the row would wait. A
    /// callee may just have written what it was lent.
    pub fn waits_in_row(&self, f: &Func, g: u16, at: u32, word: Addr) -> bool {
        if self.groups[g as usize % GROUPS].w != Width::W64 {
            return false;
        }
        let near = around(self.rows, at);
        let is_slot = matches!((word.base, word.index), (Base::Area, Index::None));
        for row in near.first..end_of(near) {
            match line(f, row) {
                Inst::Call { .. } if is_slot && row < at => return true,
                Inst::Store { addr, src, .. }
                    if same_addr(addr, word) && self.group_of(src) == NONE => {
                    return true;
                }
                _ => {}
            }
        }
        false
    }

    /// One line does the work of a row.
    pub fn saved_in_row(&self, g: u16) -> i64 {
        let group = self.groups[g as usize % GROUPS];
        (group.place > 0) as i64 - group.is_kept as i64
    }

    /// Whether the line stands among those of the group's row.
    pub fn parts_row(&self, g: u16, row: u32) -> bool {
        let (mut before, mut after) = (false, false);
        for k in 0..ROW {
            let group = self.groups[(self.row_of(g) as usize + k) % GROUPS];
            let at = self.here(group.members[0]);
            before |= at < row;
            after |= at >= row && at != u32::MAX;
        }
        before && after
    }

    /// Whether the number's own lines stay, so that no line takes it from its word.
    pub fn is_kept(&self, a: Operand) -> bool {
        let g = self.group_of(a);
        g != NONE && self.groups[g as usize % GROUPS].is_kept
    }

    fn keep_one(&mut self, a: Operand) -> bool {
        let g = self.group_of(a);
        let is_new = g != NONE
            && self.groups[g as usize % GROUPS].w == Width::W64
            && !self.is_kept(a);
        self.groups[g as usize % GROUPS].is_kept |= is_new;
        is_new
    }

    fn keep_listed(&mut self, list: &Regs) -> bool
        requires { Room_ list.now }
    {
        let mut any = false;
        for k in 0..list.len {
            any |= self.keep_one(reg(list.regs[k]));
        }
        any
    }

    fn note_worked_on(&mut self, list: &Regs)
        requires { Room_ list.now }
    {
        for k in 0..list.len {
            self.is_worked_on[list.regs[k].id as usize % REGS] = true;
        }
    }

    fn note_readers(&mut self, f: &Func, set: &LaneSet, b: usize, list: &mut Regs)
        requires { Good f.now × (b < f.now.nblocks) × Room_ list.old }
        ensures { Room_ list.new }
    {
        let insts = f.blocks[b].insts;
        self.enter(f, insts);
        list_end(f, b, list);
        self.note_worked_on(list);
        for back in 0..insts.len {
            let row = end_of(insts).wrapping_sub(back).wrapping_sub(1);
            let inst = line(f, row);
            let only_moves =
                matches!(inst, Inst::Move { dst, .. } if !self.is_worked_on[dst.id as usize % REGS]);
            if !only_moves && !self.is_covered(f, set, inst) && !self.stores_part(inst) {
                list_reads(f, row, list);
                self.note_worked_on(list);
            }
        }
    }

    fn keep_sources(&mut self, f: &Func, list: &mut Regs) -> bool
        requires { Good f.now × Room_ list.old }
        ensures { Room_ list.new }
    {
        let mut any = false;
        for back in 0..f.ninsts {
            let row = (f.ninsts - 1 - back) as u32;
            if let Some(dst) = dst_of(&line(f, row))
                && self.is_kept(reg(dst))
            {
                list_reads(f, row, list);
                any |= self.keep_listed(list);
            }
        }
        any
    }

    /// A line in a loop would wait long for a number to leave its word. Where such lines read one
    /// number of a row, the lines that make it stay.
    pub fn keep_lone(&mut self, f: &Func, a: &Analyses, set: &LaneSet, list: &mut Regs)
        requires { Good f.now × Room_ list.old }
        ensures { Room_ list.new }
    {
        if !self.has_rows {
            return;
        }
        for r in 0..f.nregs {
            self.is_worked_on[r] = false;
        }
        for _round in 0..MOVES {
            for b in 0..f.nblocks {
                if a.loops.depth[b] > 0 {
                    self.note_readers(f, set, b, list);
                }
            }
        }
        for g in 0..self.ngroups {
            let group = self.groups[g % GROUPS];
            let is_read = self.is_worked_on[group.members[0].id as usize % REGS];
            self.groups[g % GROUPS].is_kept = is_read && group.w == Width::W64;
        }
        for g in 0..self.ngroups {
            let first = self.row_of((g % GROUPS) as u16) as usize;
            let row = self.groups.iter().skip(first).take(ROW);
            if first == g
                && self.groups[g % GROUPS].w == Width::W64
                && row.filter(|it| it.is_kept).count() > 1
            {
                for k in 0..ROW {
                    self.groups[(first + k) % GROUPS].is_kept = false;
                }
            }
        }
        for _round in 0..ROUNDS {
            if !self.keep_sources(f, list) {
                return;
            }
        }
    }

    /// Forms the rows of the words that the lines of the row read.
    pub fn grow_row_back(&mut self, f: &Func, set: &LaneSet, g: u16) -> bool {
        if self.row_of(g) != g {
            return false;
        }
        let (mut left, mut right) = ([imm(0); ROW], [imm(0); ROW]);
        for k in 0..ROW {
            match self.shape(f, set, g.wrapping_add(k as u16)) {
                Some(Shape::Both { a, b, .. }) => (left[k], right[k]) = (a[0], b[0]),
                Some(Shape::Count { a, .. } | Shape::Move { a }) => left[k] = a[0],
                _ => return false,
            }
        }
        let first = self.form_row(&left);
        self.form_row(&right) || first
    }
}
