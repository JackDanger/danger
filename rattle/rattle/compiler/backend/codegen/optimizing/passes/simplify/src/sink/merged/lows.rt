// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A number that a loop carries and cuts to a few bits in each turn gets a word beside it that is
//! not cut. What reads the number cuts the word. `vector` takes such a word as a sum or a counter.

ghost { from Rattle.mid.specs.Grown use RowsGrew, Sized };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::edit;
use crate::sink::merged::facts::{CROSSING, FACTS, LANES, Role};
use crate::sink::merged::shares::{Lane, gives_small, lane_of};
use crate::sink::merged::{
    GROUPS, Group, NONE, Tables, dst_of, end_of, is_loop, line, list_end, list_reads, list_writes,
};
use ids::{Class, Label, Run};
use machine::{Size, Width};
use mid::{BinOp, Func, Inst, LaneOp, Operand, REGS, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{is_imm, reg, same};
use mid_func::regs::Regs;

/// The most lines of a turn, and of the way from a number to its next value.
const MAX_TURN: u32 = 64;

const MAX_LINKS: usize = 8;

/// The most numbers of one search. Each has a few facts that cross blocks.
const MAX_WAYS: usize = CROSSING / 3;

const ROUNDS: u32 = 8;

/// The registers from a number's next value back to the one that the turn took it into.
#[derive(Clone, Copy)]
struct Way {
    links: [Reg; MAX_LINKS],
    len: usize,
    w: Width,
    /// The lines that compute, and those of them that add a number.
    works: u32,
    steps: u32,
}

fn writer(f: &Func, turn: Run, r: Reg) -> Option<Inst> {
    let mut lines = f
        .insts
        .iter()
        .skip(turn.first as usize)
        .take(turn.len as usize);
    lines
        .find(|it| matches!(dst_of(it), Some(dst) if dst.id == r.id))
        .copied()
}

/// The first few registers that sums, differences and cuts make of what the turn takes from `phi`.
fn made_of(f: &Func, turn: Run, phi: Reg) -> [Reg; MAX_LINKS] {
    let mut made = [phi; MAX_LINKS];
    let mut len = 1;
    for row in turn.first..end_of(turn) {
        let (dst, a, b) = match line(f, row) {
            Inst::Move { dst, src } if same(src, reg(phi)) => (dst, src, src),
            Inst::Zext { dst, src, .. } => (dst, reg(src), reg(src)),
            Inst::Bin {
                op: BinOp::Add,
                dst,
                lhs,
                rhs,
                ..
            } => (dst, lhs, rhs),
            Inst::Bin {
                op: BinOp::Sub,
                dst,
                lhs,
                ..
            } => (dst, lhs, lhs),
            _ => continue,
        };
        if len < MAX_LINKS && (is_among(&made, a) || is_among(&made, b)) {
            made[len] = dst;
            len += 1;
        }
    }
    made
}

fn is_kept(f: &Func, turn: Run, a: Operand) -> bool {
    match a {
        Operand::Reg { reg: r } => writer(f, turn, r).is_none(),
        Operand::Imm { .. } => true,
    }
}

fn is_among(made: &[Reg; MAX_LINKS], a: Operand) -> bool {
    made.iter().any(|it| same(reg(*it), a))
}

/// The way round the loop of the number that `phi` carries, whose next value is `next`.
fn way_of(f: &Func, turn: Run, phi: Reg, next: Reg) -> Option<Way> {
    let mut way = Way {
        links: [phi; MAX_LINKS],
        len: 1,
        w: Width::W32,
        works: 0,
        steps: 0,
    };
    let (Inst::Zext { .. } | Inst::Bin { s: Size::S32, .. }) = writer(f, turn, next)? else {
        return None;
    };
    let made = made_of(f, turn, phi);
    let mut at = next;
    for k in 1..MAX_LINKS {
        (way.links[k], way.len) = (at, k + 1);
        match writer(f, turn, at)? {
            Inst::Move { src, .. } if same(src, reg(phi)) => return Some(way),
            Inst::Zext { from, src, .. } if way.w == Width::W32 || way.w == from => {
                (way.w, at) = (from, src);
            }
            Inst::Bin {
                op: BinOp::Add | BinOp::Sub,
                s: Size::S32,
                lhs,
                rhs,
                ..
            } if is_among(&made, reg(at)) => {
                way.works = way.works.saturating_add(1);
                let (on, by) = if is_among(&made, lhs) {
                    (lhs, rhs)
                } else {
                    (rhs, lhs)
                };
                way.steps = way.steps.saturating_add(is_kept(f, turn, by) as u32);
                let Operand::Reg { reg: before } = on else {
                    return None;
                };
                at = before;
            }
            _ => return None,
        }
    }
    None
}

fn is_tested(term: Term, way: &Way) -> bool {
    let Term::Branch {
        test: Test::Int { lhs, rhs, .. },
        ..
    } = term
    else {
        return true;
    };
    let mut links = way.links.iter().take(way.len);
    links.any(|it| same(reg(*it), lhs) || same(reg(*it), rhs))
}

/// Whether the number is cut below 32 bits, or counts in 32 bits beside the loop's own counter.
fn gains(term: Term, way: &Way) -> bool {
    let counts = way.works == 1 && way.steps == 1;
    way.works > 0 && (way.w != Width::W32 || counts) && !is_tested(term, way)
}

fn touches_memory(f: &Func, turn: Run) -> bool {
    let mut lines = f
        .insts
        .iter()
        .skip(turn.first as usize)
        .take(turn.len as usize);
    lines.any(|it| matches!(*it, Inst::Load { .. } | Inst::Store { .. }))
}

/// The way of the number to which the row hands its next value, if it gains.
fn way_at(f: &Func, b: usize, row: u32) -> Option<Way>
    requires { Good f.now × (b < f.now.nblocks) }
{
    let block = f.blocks[b];
    let Inst::Move {
        dst,
        src: Operand::Reg { reg: next },
    } = line(f, row)
    else {
        return None;
    };
    let way = way_of(f, block.insts, dst, next)?;
    gains(block.term, &way).then_some(way)
}

fn is_turn(f: &Func, b: usize) -> bool
    requires { Good f.now × (b < f.now.nblocks) }
{
    let turn = f.blocks[b].insts;
    is_loop(f, b) && turn.len <= MAX_TURN && touches_memory(f, turn)
}

pub fn some_are_cut(f: &Func) -> bool
    requires { Good f.now }
{
    for b in 0..f.nblocks {
        if is_turn(f, b) {
            let turn = f.blocks[b].insts;
            for row in turn.first..end_of(turn) {
                if way_at(f, b, row).is_some() {
                    return true;
                }
            }
        }
    }
    false
}

impl Tables {
    fn form_low(&mut self, f: &Func, r: Reg, w: Width) -> bool {
        let id = r.id as usize % REGS;
        if self.ngroups >= GROUPS
            || self.group[id] != NONE
            || self.is_param[id]
            || f.classes[id] != Class::Int
        {
            return false;
        }
        let g = self.ngroups;
        (self.group[id], self.lane[id]) = (g as u16, 0);
        self.groups[g] = Group::new(w, [r; LANES], 0);
        self.groups[g].is_low = true;
        self.ngroups = g + 1;
        true
    }

    /// Returns how many numbers the loop cuts.
    fn seed_lows(&mut self, f: &Func, b: usize) -> usize
        requires { Good f.now × (b < f.now.nblocks) }
    {
        let (turn, mut ways) = (f.blocks[b].insts, 0usize);
        for row in turn.first..end_of(turn) {
            if let Some(way) = way_at(f, b, row) {
                ways = ways.saturating_add(1);
                for k in 0..way.len {
                    let link = way.links[k % MAX_LINKS];
                    if self.form_low(f, link, way.w) {
                        let g = self.group_of(reg(link)) as usize % GROUPS;
                        self.groups[g].is_in_loop = true;
                        self.groups[g].counts = way.works == way.steps;
                    }
                }
            }
        }
        ways
    }

    fn width_of(&self, a: Operand) -> Option<Width> {
        let g = self.group_of(a);
        (g != NONE).then_some(self.groups[g as usize % GROUPS].w)
    }

    /// Moves hand words on, and take them from what they move.
    fn grow_lows(&mut self, f: &Func) -> bool
        requires { Good f.now }
    {
        let mut any = false;
        for row in 0..f.ninsts {
            if let Inst::Move {
                dst,
                src: Operand::Reg { reg: src },
            } = f.insts[row]
            {
                match (self.width_of(reg(dst)), self.width_of(reg(src))) {
                    (None, Some(w)) => any |= self.form_low(f, dst, w),
                    (Some(w), None) => any |= self.form_low(f, src, w),
                    _ => {}
                }
            }
        }
        any
    }

    /// The word, if the operand is a number of this width that has one.
    fn low_word(&self, a: Operand, w: Width) -> Operand {
        if self.width_of(a) == Some(w) {
            reg(self.groups[self.group_of(a) as usize % GROUPS].word)
        } else {
            a
        }
    }

    /// The line that makes the word of the number that `inst` writes, and whether it does without
    /// that number.
    fn low_line(&self, inst: Inst, group: &Group) -> (Inst, bool) {
        let (dst, w) = (group.word, group.w);
        match lane_of(inst, w) {
            Lane::Move(a) if is_imm(a) || self.width_of(a) == Some(w) => {
                let src = self.low_word(a, w);
                (Inst::Move { dst, src }, true)
            }
            Lane::Both(LaneOp::Each { op }, a, b) if group.is_in_loop => {
                let s = if is_imm(b) || group.counts {
                    Size::S64
                } else {
                    Size::S32
                };
                let (lhs, rhs) = (self.low_word(a, w), self.low_word(b, w));
                let made = Inst::Bin {
                    op,
                    s,
                    dst,
                    lhs,
                    rhs,
                };
                (made, true)
            }
            _ => {
                let src = reg(group.members[0]);
                (Inst::Move { dst, src }, false)
            }
        }
    }

    /// Whether a word replaces what the line does.
    fn is_replaced(&self, inst: Inst) -> bool {
        let Some(dst) = dst_of(&inst) else {
            return false;
        };
        let g = self.group_of(reg(dst));
        g != NONE && self.low_line(inst, &self.groups[g as usize % GROUPS]).1
    }

    fn settle_lows(&mut self, f: &Func) -> bool
        requires { Good f.now }
    {
        let mut changed = false;
        for row in 0..f.ninsts {
            let inst = f.insts[row];
            if let Some(dst) = dst_of(&inst)
                && let Some(w) = self.width_of(reg(dst))
            {
                let fits = match inst {
                    Inst::Move { src, .. } => self.is_small(src, w),
                    _ => gives_small(inst, w),
                };
                let g = self.group_of(reg(dst)) as usize % GROUPS;
                changed |= self.groups[g].exact && !fits;
                self.groups[g].exact &= fits;
            }
        }
        changed
    }

    fn are_exact(&self, list: &Regs) -> bool
        requires { Room_ list.now }
    {
        for k in 0..list.len {
            let g = self.group_of(reg(list.regs[k]));
            if g != NONE && !self.groups[g as usize % GROUPS].exact {
                return false;
            }
        }
        true
    }

    fn names_low(&self, list: &Regs) -> bool
        requires { Room_ list.now }
    {
        let mut named = list.regs.iter().take(list.len);
        named.any(|it| self.group_of(reg(*it)) != NONE)
    }

    /// Whether each line that stays can have its numbers, and lines that the check knows write
    /// them.
    fn can_take(&self, f: &Func) -> bool
        requires { Good f.now }
    {
        let mut list = Regs::new();
        for row in 0..f.ninsts {
            let inst = f.insts[row];
            list_writes(f, row as u32, &mut list);
            let is_known = matches!(
                inst,
                Inst::Move { .. } | Inst::Bin { .. } | Inst::Zext { .. } | Inst::Load { .. }
            );
            if !is_known && self.names_low(&list) {
                return false;
            }
            list_reads(f, row as u32, &mut list);
            if !self.is_replaced(inst) && !self.are_exact(&list) {
                return false;
            }
        }
        for b in 0..f.nblocks {
            list_end(f, b, &mut list);
            if !self.are_exact(&list) {
                return false;
            }
        }
        true
    }

    fn plan_lows(&mut self, f: &Func, from: usize) -> bool
        requires { Good f.now }
    {
        self.survey(f);
        let mut ways = 0usize;
        for b in from..f.nblocks {
            if ways < MAX_WAYS {
                self.seeded = b + 1;
                if is_turn(f, b) {
                    ways = ways.saturating_add(self.seed_lows(f, b));
                }
            }
        }
        for _round in 0..ROUNDS {
            if !self.grow_lows(f) {
                break;
            }
        }
        for _round in 0..ROUNDS {
            if !self.settle_lows(f) {
                self.note_crossing(f);
                return self.can_take(f) && self.spread(f);
            }
        }
        false
    }

    fn take_lows(&mut self, out: &mut Func, list: &Regs)
        requires { Sized out.old × Room_ list.now }
        ensures { Sized out.new × RowsGrew out.old out.new }
    {
        for k in 0..list.len {
            let dst = list.regs[k];
            let g = self.group_of(reg(dst));
            if g != NONE {
                let group = self.groups[g as usize % GROUPS];
                let (from, src) = (group.w, group.word);
                self.push(out, Inst::Zext { from, dst, src }, Role::Taken);
            }
        }
    }

    fn write_low_row(&mut self, f: &Func, out: &mut Func, row: u32, list: &mut Regs)
        requires { Good f.now × (row < f.now.ninsts) × Sized out.old × Room_ list.old }
        ensures { Sized out.new × RowsGrew out.old out.new × Room_ list.new }
    {
        let inst = line(f, row);
        if !self.is_replaced(inst) {
            list_reads(f, row, list);
            self.take_lows(out, list);
        }
        self.keep(f, out, row);
        if let Some(dst) = dst_of(&inst)
            && self.group_of(reg(dst)) != NONE
        {
            let group = self.groups[self.group_of(reg(dst)) as usize % GROUPS];
            let (made, fact) = (self.low_line(inst, &group).0, group.fact);
            self.push(out, made, Role::Makes { fact });
        }
    }

    fn write_low_block(&mut self, f: &Func, out: &mut Func, b: Label)
        requires { Good f.now × (b.id < f.now.nblocks) × Sized out.old }
        ensures { Sized out.new }
    {
        let mut list = Regs::new();
        let insts = f.blocks[b.id as usize].insts;
        build::start(out, b);
        for row in insts.first..insts.first + insts.len {
            self.write_low_row(f, out, row, &mut list);
        }
        list_end(f, b.id as usize, &mut list);
        self.take_lows(out, &list);
        let term = edit::copy_term(f, out, f.blocks[b.id as usize].term);
        build::end(out, b, term);
    }
}

/// Writes the result to `out`, and returns whether numbers got words. It looks at the loops from
/// block `from` on, as far as there is room.
pub fn uncut(f: &Func, out: &mut Func, t: &mut Tables, from: usize) -> bool
    requires { Good f.now × Sized out.old }
    ensures { Sized out.new }
{
    if !t.plan_lows(f, from) || t.ngroups == 0 {
        return false;
    }
    edit::begin(f, out);
    edit::name_blocks(f, out);
    t.name_words(out, true);
    t.name_words(out, false);
    for b in 0..f.nblocks {
        t.write_low_block(f, out, Label { id: b as u32 });
    }
    !out.full && t.nfacts < FACTS
}
