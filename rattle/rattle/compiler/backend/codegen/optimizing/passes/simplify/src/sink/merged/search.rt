// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds numbers that go through like lines, from neighbors in memory and halves of words.

ghost { from Rattle.simplify.specs.Kept use Good };

use crate::sink::merged::facts::{LANES, lanes_of};
use crate::sink::merged::shapes::{Parts, Shape, shape_of};
use crate::sink::merged::shares::{
    Lane, commutes, halved, is_past, joined, lane_of, lowered, raised,
};
use crate::sink::merged::{GROUPS, Group, NONE, Tables, dst_of, end_of, line};
use ids::Run;
use machine::Width;
use mid::{Addr, Func, Inst, LaneSet, Operand, REGS, Reg};
use mid_func::lanes;
use mid_func::operand::{reg, same};
use support::word;

/// How many rows apart the lines of a group may stand.
pub const NEAR: u32 = 160;

const ROUNDS: u32 = 8;

const NO_REG: Reg = Reg { id: u32::MAX };

/// Where a word lies among those of a register of 32 bytes.
fn place_of(addr: Addr) -> u8 {
    ((addr.disp >> 3) & 3) as u8
}

fn access(inst: Inst) -> Option<(Width, Addr, Operand, bool)> {
    match inst {
        Inst::Load { w, dst, addr } => Some((w, addr, reg(dst), false)),
        Inst::Store { w, addr, src } => Some((w, addr, src, true)),
        _ => None,
    }
}

impl Tables {
    pub fn group_of(&self, a: Operand) -> u16 {
        match a {
            Operand::Reg { reg } => self.group[reg.id as usize % REGS],
            Operand::Imm { .. } => NONE,
        }
    }

    pub fn lane_at(&self, a: Operand) -> usize {
        match a {
            Operand::Reg { reg } => self.lane[reg.id as usize % REGS] as usize,
            Operand::Imm { .. } => 0,
        }
    }

    /// The group whose members are the parts, in their order.
    pub fn group_with(&self, parts: &Parts, w: Width) -> u16 {
        let g = self.group_of(parts[0]);
        if g == NONE || self.groups[g as usize % GROUPS].w != w {
            return NONE;
        }
        for k in 0..lanes_of(w) {
            let part = parts[k % LANES];
            if self.group_of(part) != g || self.lane_at(part) != k {
                return NONE;
            }
        }
        g
    }

    pub fn form(&mut self, parts: &Parts, w: Width, place: u8) -> bool {
        if self.ngroups >= GROUPS {
            return false;
        }
        let mut members = [NO_REG; LANES];
        for k in 0..lanes_of(w) {
            let Operand::Reg { reg } = parts[k % LANES] else {
                return false;
            };
            if self.group[reg.id as usize % REGS] != NONE || self.is_param[reg.id as usize % REGS] {
                return false;
            }
            for earlier in 0..k {
                if members[earlier % LANES].id == reg.id {
                    return false;
                }
            }
            members[k % LANES] = reg;
        }
        let g = self.ngroups % GROUPS;
        for k in 0..lanes_of(w) {
            let id = members[k % LANES].id as usize % REGS;
            self.group[id] = g as u16;
            self.lane[id] = (k % LANES) as u8;
        }
        self.groups[g] = Group::new(w, members, place);
        self.ngroups = g + 1;
        true
    }

    /// The access of the same kind and width at that distance from `addr`.
    fn neighbor(f: &Func, rows: Run, inst: Inst, bytes: u64) -> Option<Operand> {
        let (w, addr, _, stores) = access(inst)?;
        for row in rows.first..end_of(rows) {
            if let Some((x, other, value, also)) = access(line(f, row))
                && x == w
                && also == stores
                && is_past(addr, other, bytes)
            {
                return Some(value);
            }
        }
        None
    }

    fn seed_access(&mut self, f: &Func, near: Run, inst: Inst, stores: bool) {
        let Some((w, addr, value, is_store)) = access(inst) else {
            return;
        };
        if is_store != stores || w == Width::W64 || addr.disp & 7 != 0 {
            return;
        }
        let mut parts = [value; LANES];
        for k in 1..lanes_of(w) {
            let bytes = k as u64 * word::bytes(w) as u64;
            let Some(next) = Tables::neighbor(f, near, inst, bytes) else {
                return;
            };
            parts[k % LANES] = next;
        }
        self.form(&parts, w, place_of(addr));
    }

    fn seed_halves(&mut self, f: &Func, near: Run, inst: Inst) {
        let (Some(whole), Some(low)) = (halved(inst), dst_of(&inst)) else {
            return;
        };
        for row in near.first..end_of(near) {
            let other = line(f, row);
            if let (Some(of), Some(high)) = (lowered(other), dst_of(&other))
                && same(of, reg(whole))
            {
                return self.form_halves(reg(low), reg(high));
            }
        }
    }

    fn form_halves(&mut self, low: Operand, high: Operand) {
        let mut parts = [low; LANES];
        parts[1] = high;
        let place = self.halved;
        if self.form(&parts, Width::W32, place & 3) {
            self.halved = place.wrapping_add(1);
        }
    }

    fn raised_here(&self, f: &Func, a: Operand) -> Option<Operand> {
        let Operand::Reg { reg } = a else {
            return None;
        };
        let row = self.here(reg);
        if row == u32::MAX || self.uses[reg.id as usize % REGS] != 1 {
            return None;
        }
        raised(line(f, row))
    }

    /// The halves that the line joins to a word.
    pub fn halves_of(&self, f: &Func, inst: Inst) -> Option<(Operand, Operand)> {
        let (x, y) = joined(inst)?;
        if let Some(high) = self.raised_here(f, y) {
            return Some((x, high));
        }
        Some((y, self.raised_here(f, x)?))
    }

    fn seed_join(&mut self, f: &Func, inst: Inst) {
        if let Some((low, high)) = self.halves_of(f, inst) {
            self.form_halves(low, high);
        }
    }

    fn seed(&mut self, f: &Func, set: &LaneSet, insts: Run, stores: bool) {
        self.enter(f, insts);
        for row in insts.first..end_of(insts) {
            let inst = line(f, row);
            let near = around(insts, row);
            self.seed_access(f, near, inst, stores);
            if !stores {
                self.seed_halves(f, near, inst);
                self.seed_row(f, set, near, row);
            } else {
                self.seed_join(f, inst);
            }
        }
    }

    /// The lines of the block in hand that write the group's members.
    pub fn lines_of(&self, f: &Func, g: u16) -> Option<[Inst; LANES]> {
        let group = self.groups[g as usize % GROUPS];
        let mut lines = [Inst::Nop; LANES];
        for k in 0..lanes_of(group.w) {
            let row = self.here(group.members[k % LANES]);
            if row == u32::MAX {
                return None;
            }
            lines[k % LANES] = line(f, row);
        }
        Some(lines)
    }

    /// Turns the operands of lanes round where that makes a group of them.
    pub fn straightened(&self, shape: Shape, w: Width) -> Shape {
        let Shape::Both { op, mut a, mut b } = shape else {
            return shape;
        };
        if !commutes(op) {
            return shape;
        }
        let (left, right) = (self.group_of(a[0]), self.group_of(b[0]));
        for k in 1..lanes_of(w) {
            let (x, y) = (a[k % LANES], b[k % LANES]);
            let is_straight = (left != NONE && self.group_of(x) == left)
                || (right != NONE && self.group_of(y) == right);
            let is_crossed = (left != NONE && self.group_of(y) == left)
                || (right != NONE && self.group_of(x) == right);
            if is_crossed && !is_straight {
                a[k % LANES] = y;
                b[k % LANES] = x;
            }
        }
        Shape::Both { op, a, b }
    }

    pub fn shape(&self, f: &Func, set: &LaneSet, g: u16) -> Option<Shape> {
        let w = self.groups[g as usize % GROUPS].w;
        let lines = self.lines_of(f, g)?;
        Some(self.straightened(shape_of(&lines, w, set), w))
    }

    fn grow_back(&mut self, f: &Func, set: &LaneSet, g: u16) -> bool {
        let group = self.groups[g as usize % GROUPS];
        if group.w == Width::W64 {
            return self.grow_row_back(f, set, g);
        }
        match self.shape(f, set, g) {
            Some(Shape::Both { a, b, .. }) => {
                let first = self.form(&a, group.w, group.place);
                self.form(&b, group.w, group.place) || first
            }
            Some(Shape::Count { a, .. } | Shape::Move { a }) => self.form(&a, group.w, group.place),
            _ => false,
        }
    }

    /// Whether `other` does to lane `k` of the group what `first` does to its lane 0.
    fn goes_with(&self, first: Lane, other: Lane, g: u16, k: usize, on_left: bool) -> bool {
        let (x, y) = match (first, other) {
            (Lane::Both(op, ..), Lane::Both(also, x, y)) if lanes::same(op, also) => {
                let (x, y) = if on_left { (x, y) } else { (y, x) };
                (x, if commutes(op) { y } else { x })
            }
            (Lane::Count(_, _, by), Lane::Count(_, x, count)) if by == count => (x, x),
            (Lane::Move(_), Lane::Move(x)) => (x, x),
            _ => return false,
        };
        (self.group_of(x) == g && self.lane_at(x) == k)
            || (self.group_of(y) == g && self.lane_at(y) == k)
    }

    pub fn like_line(
        &self,
        f: &Func,
        near: Run,
        first: Lane,
        g: u16,
        k: usize,
        left: bool,
    ) -> Operand {
        let w = self.groups[g as usize % GROUPS].w;
        for row in near.first..end_of(near) {
            let inst = line(f, row);
            if let Some(dst) = dst_of(&inst)
                && self.group_of(reg(dst)) == NONE
                && self.goes_with(first, lane_of(inst, w), g, k, left)
            {
                return reg(dst);
            }
        }
        Operand::Imm { bits: 0 }
    }

    fn grow_from(
        &mut self,
        f: &Func,
        set: &LaneSet,
        near: Run,
        inst: Inst,
        from: Operand,
        left: bool,
    ) -> bool {
        let g = self.group_of(from);
        let Some(dst) = dst_of(&inst) else {
            return false;
        };
        if g == NONE || self.lane_at(from) != 0 {
            return false;
        }
        let group = self.groups[g as usize % GROUPS];
        if group.w == Width::W64 {
            return self.grow_row(f, set, near, inst, g, left);
        }
        let first = lane_of(inst, group.w);
        let mut parts = [reg(dst); LANES];
        for k in 1..lanes_of(group.w) {
            parts[k % LANES] = self.like_line(f, near, first, g, k, left);
        }
        self.form(&parts, group.w, group.place)
    }

    fn grow_on(&mut self, f: &Func, set: &LaneSet, near: Run, inst: Inst) -> bool {
        let (lhs, rhs) = match inst {
            Inst::Bin { lhs, rhs, .. } => (lhs, rhs),
            Inst::Select { yes, no, .. } => (yes, no),
            Inst::FloatBin { lhs, rhs, .. } => (reg(lhs), reg(rhs)),
            Inst::Move { src, .. } => (src, src),
            Inst::Zext { src, .. } | Inst::Un { src, .. } => (reg(src), reg(src)),
            _ => return false,
        };
        self.grow_from(f, set, near, inst, lhs, true)
            || self.grow_from(f, set, near, inst, rhs, false)
    }

    fn grow(&mut self, f: &Func, set: &LaneSet, insts: Run) -> bool {
        let mut any = false;
        for row in insts.first..end_of(insts) {
            let inst = line(f, row);
            let Some(dst) = dst_of(&inst) else {
                continue;
            };
            let g = self.group_of(reg(dst));
            if g == NONE {
                any |= self.grow_on(f, set, around(insts, row), inst);
            } else if self.lane_at(reg(dst)) == 0 {
                any |= self.grow_back(f, set, g);
            }
        }
        any
    }

    /// Starts from loads and halves, or from stores and joins, in the first `seeded` blocks.
    pub fn find(&mut self, f: &Func, set: &LaneSet, stores: bool, seeded: usize)
        requires { Good f.now }
    {
        for b in 0..seeded.min(f.nblocks) {
            self.seed(f, set, f.blocks[b].insts, stores);
        }
        for _round in 0..ROUNDS {
            let mut any = false;
            for b in 0..f.nblocks {
                self.enter(f, f.blocks[b].insts);
                any |= self.grow(f, set, f.blocks[b].insts);
            }
            if !any {
                return;
            }
        }
    }
}

pub fn around(insts: Run, row: u32) -> Run {
    let first = row.saturating_sub(NEAR).max(insts.first);
    let end = row.saturating_add(NEAR).min(end_of(insts));
    Run {
        first,
        len: end.saturating_sub(first),
    }
}
