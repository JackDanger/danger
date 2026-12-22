// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search for packs: from stores to neighboring words, back through the lines that made them.

ghost { from Rattle.simplify.specs.Kept use Good };

use crate::edit;
use crate::edit::Written;
use crate::sink::packs::fields::has_fields;
use crate::sink::packs::rising::Mates;
use crate::sink::packs::{LANES, NONE, PACKS, Pack, Tables, WINDOW, on_lanes};
use ids::Class;
use machine::{Float, FloatUn, Width};
use mid::{Addr, FloatOp, Func, INSTS, Inst, LaneOp, LaneSet, Operand, REGS, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, reg, same, same_start};

/// What a group of packs has to save, in lines.
const MIN_GAIN: u32 = 2;

fn is_float(f: &Func, a: Operand) -> bool {
    match a {
        Operand::Reg { reg } => f.classes[reg.id as usize % REGS] == Class::Float,
        Operand::Imm { .. } => false,
    }
}

/// Where a word of a vector register is stored.
fn stored_at(f: &Func, inst: Inst) -> Option<Addr> {
    match inst {
        Inst::Store {
            w: Width::W64,
            addr,
            src,
        } if is_float(f, src) => Some(addr),
        _ => None,
    }
}

pub fn follows(low: Addr, high: Addr) -> bool {
    same_start(low, high) && low.disp as i64 + 8 == high.disp as i64
}

/// What a division or a root costs, in lines. Two or four side by side take little longer than one.
const SLOW: u32 = 6;

/// How many other lines run while one does: six cycles at four lines each.
const LINES_BESIDE: usize = 24;

/// The depth of a line that waits for the turn before. Its time goes in waiting, packed or not.
const CARRIED: u8 = u8::MAX;

fn is_slow(inst: Inst) -> bool {
    matches!(
        inst,
        Inst::FloatBin {
            op: FloatOp::Div | FloatOp::Of { op: FloatUn::Sqrt },
            f: Float::F64,
            ..
        }
    )
}

/// Whether the function works on doubles and stores or loads two words of vector registers, or has
/// two slow lines, or takes one field of several items.
pub fn may_pack(f: &Func) -> bool
    requires { Good f.now }
{
    let (mut stores, mut loads, mut slow, mut works) = (0u32, 0u32, 0u32, false);
    for row in 0..f.ninsts {
        let inst = f.insts[row];
        stores = stores.saturating_add(stored_at(f, inst).is_some() as u32);
        let is_load =
            matches!(inst, Inst::Load { w: Width::W64, dst, .. } if is_float(f, reg(dst)));
        loads = loads.saturating_add(is_load as u32);
        slow = slow.saturating_add(is_slow(inst) as u32);
        works |= matches!(inst, Inst::FloatBin { f: Float::F64, .. }) || is_on_singles(inst);
    }
    works && (stores >= 2 || loads >= 2 || slow >= 2) || has_fields(f)
}

/// Whether the line works on a word of two floats.
fn is_on_singles(inst: Inst) -> bool {
    matches!(
        inst,
        Inst::Lanes {
            op: LaneOp::Float { .. },
            w: Width::W32,
            ..
        }
    )
}

/// Whether each word of the result comes from the same words of the operands.
fn is_wordwise(op: LaneOp) -> bool {
    matches!(
        op,
        LaneOp::Each { .. }
            | LaneOp::Float { .. }
            | LaneOp::FloatTest { .. }
            | LaneOp::FloatChoose { .. }
            | LaneOp::Test { .. }
            | LaneOp::Choose { .. }
            | LaneOp::Vector {
                op: VectorOp::AndNot
            }
    )
}

/// Whether the second line does to the next word what the first does.
pub fn alike(f: &Func, set: &LaneSet, a: Inst, b: Inst) -> bool {
    match (on_lanes(a), on_lanes(b)) {
        (
            Inst::Load {
                w: Width::W64,
                dst,
                addr,
            },
            Inst::Load {
                w: Width::W64,
                dst: other,
                addr: next,
            },
        ) => follows(addr, next) && is_float(f, reg(dst)) && is_float(f, reg(other)),
        (
            Inst::Lanes { op, w, .. },
            Inst::Lanes {
                op: other,
                w: x,
                ..
            },
        ) => lanes::same(op, other) && w == x && is_wordwise(op) && lanes::has(set, op, w),
        _ => false,
    }
}

/// Operand `nth` of a line of a pack that holds a word, or a number.
pub fn operand(inst: Inst, nth: usize) -> Operand {
    match on_lanes(inst) {
        Inst::Lanes { lhs, rhs, .. } => if nth == 0 { lhs } else { rhs },
        Inst::Store { src, .. } if nth == 0 => src,
        _ => imm(0),
    }
}

/// Whether line `nth` is also an earlier one.
fn is_among(lines: [u16; LANES], nth: usize) -> bool {
    for k in 0..LANES {
        if k < nth && lines[k] == lines[nth % LANES] {
            return true;
        }
    }
    false
}

fn floats_read(inst: Inst) -> [Operand; 3] {
    match inst {
        Inst::Three { a, b, c, .. } => [reg(a), reg(b), reg(c)],
        Inst::FloatNeg { src, .. } => [reg(src), imm(0), imm(0)],
        Inst::Move { src, .. } => [src, imm(0), imm(0)],
        _ => [operand(inst, 0), operand(inst, 1), imm(0)],
    }
}

impl Tables {
    /// The place of the line that writes the operand.
    pub fn writer(&self, a: Operand) -> u16 {
        let Operand::Reg { reg } = a else {
            return NONE;
        };
        let row = self.home[reg.id as usize % REGS];
        if row >= self.first && ((row - self.first) as usize) < self.len {
            ((row - self.first) as usize % WINDOW) as u16
        } else {
            NONE
        }
    }

    pub fn add_pack(&mut self, lines: [u16; LANES], len: u8) -> u16 {
        if self.npacks >= PACKS {
            return NONE;
        }
        let id = self.npacks as u16;
        self.packs[self.npacks] = Pack {
            lines,
            len,
            from: [NONE; 2],
            gathers: 0,
            group: id,
            is_dropped: false,
        };
        self.npacks += 1;
        for k in 0..LANES {
            if k < len as usize {
                self.pack_of[lines[k] as usize % WINDOW] = id;
            }
        }
        id
    }

    /// The pack of these lines, which may be new.
    fn pack_for(&mut self, f: &Func, set: &LaneSet, lines: [u16; LANES], len: u8) -> u16 {
        if lines[0] == NONE {
            return NONE;
        }
        let had = self.pack_of[lines[0] as usize % WINDOW];
        if had != NONE {
            let pack = self.packs[had as usize % PACKS];
            return if pack.len == len && pack.lines == lines {
                had
            } else {
                NONE
            };
        }
        for k in 1..LANES {
            if k < len as usize {
                if lines[k] == NONE || self.pack_of[lines[k] as usize % WINDOW] != NONE {
                    return NONE;
                }
                let (a, b) = (lines[k - 1] as usize, lines[k] as usize);
                if is_among(lines, k) || !alike(f, set, self.line(f, a), self.line(f, b)) {
                    return NONE;
                }
            }
        }
        self.add_pack(lines, len)
    }

    /// Finds where operand `nth` of the pack's lines comes from.
    fn follow(&mut self, f: &Func, set: &LaneSet, id: usize, nth: usize) {
        let pack = self.packs[id % PACKS];
        let first = operand(self.line(f, pack.lines[0] as usize), nth);
        let mut lines = [NONE; LANES];
        if nth == 0 && self.is_carried(f, self.last_moves(f), first) {
            return;
        }
        let mut is_one = true;
        for k in 0..LANES {
            if k < pack.len as usize {
                let a = operand(self.line(f, pack.lines[k] as usize), nth);
                lines[k] = self.writer(a);
                is_one &= same(a, first);
            }
        }
        if is_one {
            let is_near = lines[0] != NONE;
            self.packs[id % PACKS].gathers = pack.gathers.saturating_add(is_near as u32);
            return;
        }
        let from = self.pack_for(f, set, lines, pack.len);
        self.packs[id % PACKS].from[nth % 2] = from;
        if from == NONE {
            let joins = (pack.len as u32).saturating_sub(1);
            self.packs[id % PACKS].gathers = pack.gathers.saturating_add(joins);
        } else {
            self.count_uses(from, true);
        }
    }

    fn count_uses(&mut self, id: u16, more: bool) {
        let pack = self.packs[id as usize % PACKS];
        for k in 0..LANES {
            if k < pack.len as usize {
                let uses = &mut self.packed_uses[pack.lines[k] as usize % WINDOW];
                *uses = if more {
                    uses.saturating_add(1)
                } else {
                    uses.saturating_sub(1)
                };
            }
        }
    }

    /// Whether a line outside the packs reads what a line of the pack writes.
    fn is_read_apart(&self, f: &Func, pack: Pack) -> bool {
        for k in 0..LANES {
            if k < pack.len as usize {
                let at = pack.lines[k] as usize;
                if let Written::One { dst } = edit::written_by(&self.line(f, at)) {
                    if self.uses[dst.id as usize % REGS] != self.packed_uses[at % WINDOW] {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// How many words of the pack, but its first, lines outside the packs read. Each takes a copy.
    fn read_apart(&self, f: &Func, pack: Pack) -> u32 {
        let mut count = 0u32;
        for k in 1..LANES {
            let at = pack.lines[k] as usize;
            if let Written::One { dst } = edit::written_by(&self.line(f, at)) {
                let all = self.uses[dst.id as usize % REGS];
                let apart = all.saturating_sub(self.packed_uses[at % WINDOW]);
                if k < pack.len as usize {
                    count = count.saturating_add((apart > 0) as u32);
                }
            }
        }
        count
    }

    fn is_slow(&self, f: &Func, pack: Pack) -> bool {
        is_slow(self.line(f, pack.lines[0] as usize))
    }

    /// Its words go round the loop side by side.
    fn is_sum(&self, f: &Func, pack: Pack) -> bool {
        self.goes_round(f, self.last_moves(f), self.line(f, pack.lines[0] as usize))
    }

    fn drop_pack(&mut self, id: usize) {
        let pack = self.packs[id % PACKS];
        self.packs[id % PACKS].is_dropped = true;
        for k in 0..LANES {
            if k < pack.len as usize {
                self.pack_of[pack.lines[k] as usize % WINDOW] = NONE;
            }
        }
        for nth in 0..2 {
            if pack.from[nth] != NONE {
                self.count_uses(pack.from[nth], false);
            }
        }
    }

    /// Drops the packs from `first` on of which several words are also read one at a time.
    fn drop_read_apart(&mut self, f: &Func, first: usize) {
        let mut changed = true;
        for counter in first..self.npacks {
            if !changed {
                return;
            }
            changed = false;
            for id in first..self.npacks {
                let pack = self.packs[id % PACKS];
                let stays = pack.is_dropped || self.is_slow(f, pack) || self.is_sum(f, pack);
                if !stays && self.read_apart(f, pack) > 1 {
                    self.drop_pack(id);
                    changed = true;
                }
            }
        }
    }

    /// Whether a pack gives operand `nth`, or no line of the window does.
    fn comes_whole(&self, f: &Func, pack: Pack, nth: usize) -> bool {
        let from = pack.from[nth % 2];
        if from != NONE {
            return !self.packs[from as usize % PACKS].is_dropped;
        }
        let lines = pack.lines.iter().take(pack.len as usize);
        lines
            .map(|&at| operand(self.line(f, at as usize), nth))
            .all(|a| self.writer(a) == NONE)
    }

    /// Whether the group works on doubles, and saves more lines than it costs. Fields that all go
    /// through like lines need not be parted from their items.
    fn pays(&self, f: &Func, group: usize) -> bool {
        let (mut saved, mut cost, mut works) = (0u32, MIN_GAIN, false);
        let leading = self.packs[group % PACKS];
        let mut keeps_items = self.is_spaced(f, leading.lines[0] as usize);
        for id in group..self.npacks {
            let pack = self.packs[id % PACKS];
            if pack.is_dropped || pack.group as usize != group {
                continue;
            }
            let first = self.line(f, pack.lines[0] as usize);
            let stand_apart = pack.lines[0].abs_diff(pack.lines[1]) > 1;
            works |= matches!(first, Inst::FloatBin { .. })
                || (stand_apart && is_on_singles(first));
            keeps_items &= self.comes_whole(f, pack, 0) && self.comes_whole(f, pack, 1);
            saved = saved.saturating_add(pack.len as u32).saturating_sub(1);
            cost = cost.saturating_add(pack.gathers);
            if self.is_slow(f, pack) {
                let more = (pack.len as u32).saturating_sub(1);
                saved = saved.saturating_add(more.saturating_mul(SLOW));
            }
            if !self.is_sum(f, pack) {
                cost = cost.saturating_add(self.read_apart(f, pack));
            }
            for nth in 0..2 {
                let from = pack.from[nth];
                if from != NONE && self.packs[from as usize % PACKS].is_dropped {
                    cost = cost.saturating_add(pack.len as u32);
                }
            }
        }
        let is_added = saved >= MIN_GAIN && self.is_added_up(f, leading.lines);
        keeps_items || is_added || (works && saved >= cost)
    }

    /// Drops the groups from `first` on that don't pay. Returns whether one is left.
    fn drop_costly(&mut self, f: &Func, first: usize) -> bool {
        let mut any = false;
        for group in first..self.npacks {
            if self.packs[group % PACKS].group as usize != group {
                continue;
            }
            let pays = self.pays(f, group);
            any |= pays;
            for id in group..self.npacks {
                let pack = self.packs[id % PACKS];
                if !pays && !pack.is_dropped && pack.group as usize == group {
                    self.drop_pack(id);
                }
            }
        }
        any
    }

    fn regroup(&mut self, from: u16, to: u16) {
        for id in 0..self.npacks {
            if self.packs[id % PACKS].group == from {
                self.packs[id % PACKS].group = to;
            }
        }
    }

    /// Puts the pack and those that give its operands in one group.
    fn join_groups(&mut self, id: usize) {
        for nth in 0..2 {
            let pack = self.packs[id % PACKS];
            if pack.from[nth] != NONE {
                let other = self.packs[pack.from[nth] as usize % PACKS].group;
                if other != pack.group {
                    self.regroup(other.max(pack.group), other.min(pack.group));
                }
            }
        }
    }

    /// Packs the stores and what they store.
    fn grow(&mut self, f: &Func, set: &LaneSet, stores: [u16; LANES], len: u8) {
        let first = self.npacks;
        self.add_pack(stores, len);
        for id in first..PACKS {
            if id >= self.npacks {
                break;
            }
            self.follow(f, set, id, 0);
            self.follow(f, set, id, 1);
            self.join_groups(id);
        }
    }

    /// The free store to the word after `addr`, or with `back` to the word before.
    fn beside(&self, f: &Func, addr: Addr, back: bool) -> u16 {
        for at in 0..self.len {
            if let Some(other) = stored_at(f, self.line(f, at)) {
                let is_next = if back {
                    follows(other, addr)
                } else {
                    follows(addr, other)
                };
                if is_next && self.pack_of[at % WINDOW] == NONE {
                    return (at % WINDOW) as u16;
                }
            }
        }
        NONE
    }

    /// Grows packs of up to `most` lines from the run of stores whose lowest is at `at`.
    fn seed(&mut self, f: &Func, set: &LaneSet, at: usize, most: usize) {
        let mut next = (at % WINDOW) as u16;
        for counter in 0..self.len {
            let mut stores = [NONE; LANES];
            let mut len = 0u8;
            for k in 0..LANES {
                let Some(addr) = stored_at(f, self.line(f, next as usize)) else {
                    break;
                };
                if next == NONE || k >= most {
                    break;
                }
                stores[k] = next;
                len = k as u8 + 1;
                next = self.beside(f, addr, false);
            }
            if len < 2 {
                return;
            }
            if len == 3 {
                stores[2] = NONE;
                len = 2;
            }
            self.grow(f, set, stores, len);
        }
    }

    /// Whether the word is what a move from `tail` on left in the turn before.
    pub fn is_carried(&self, f: &Func, tail: usize, a: Operand) -> bool {
        let Operand::Reg { reg } = a else {
            return false;
        };
        let row = self.home[reg.id as usize % REGS] as usize;
        if row >= f.ninsts {
            return false;
        }
        let made = f.insts[row % INSTS];
        let Inst::Move {
            src: Operand::Reg { reg: phi },
            ..
        } = made
        else {
            return false;
        };
        for at in tail..self.len {
            if let Inst::Move { dst, .. } = self.line(f, at) {
                if dst.id == phi.id {
                    return true;
                }
            }
        }
        false
    }

    /// For each line, the most slow lines on a way to it through the operands of floats, or
    /// `CARRIED`.
    fn depths(&self, f: &Func) -> [u8; WINDOW] {
        let mut depths = [0u8; WINDOW];
        let tail = self.last_moves(f);
        for at in 0..self.len {
            let mut most = 0u8;
            for a in floats_read(self.line(f, at)) {
                let from = self.writer(a);
                if self.is_carried(f, tail, a) {
                    most = CARRIED;
                } else if from != NONE {
                    let past = is_slow(self.line(f, from as usize)) as u8;
                    most = most.max(depths[from as usize % WINDOW].saturating_add(past));
                }
            }
            depths[at % WINDOW] = most;
        }
        depths
    }

    /// Packs the slow line with the next like ones that don't wait for it.
    fn seed_slow(&mut self, f: &Func, set: &LaneSet, depths: &[u8; WINDOW], at: usize) {
        let mut lines = [NONE; LANES];
        let mut len = 0u8;
        for other in at..self.len {
            let is_free = self.pack_of[other % WINDOW] == NONE;
            let is_level = depths[other % WINDOW] == depths[at % WINDOW];
            let inst = self.line(f, other);
            if (len as usize) < LANES
                && is_free
                && is_level
                && alike(f, set, self.line(f, at), inst)
            {
                lines[len as usize] = (other % WINDOW) as u16;
                len += 1;
            }
        }
        if len == 3 {
            lines[2] = NONE;
            len = 2;
        }
        if len >= 2 {
            self.grow(f, set, lines, len);
        }
    }

    /// Whether the window has too little other work to run while its slow lines do.
    fn waits_for_slow(&self, f: &Func) -> bool {
        let mut hidden = 0usize;
        for at in 0..self.len {
            if is_slow(self.line(f, at)) {
                hidden = hidden.saturating_add(LINES_BESIDE);
            }
        }
        hidden >= self.len
    }

    /// Adds the packs that end in slow lines, and returns whether there are any.
    pub fn find_slow(&mut self, f: &Func, set: &LaneSet) -> bool {
        if !self.waits_for_slow(f) {
            return false;
        }
        let first = self.npacks;
        let depths = self.depths(f);
        for at in 0..self.len {
            let is_free = self.pack_of[at % WINDOW] == NONE && depths[at % WINDOW] != CARRIED;
            if is_free && is_slow(self.line(f, at)) {
                self.seed_slow(f, set, &depths, at);
            }
        }
        self.drop_read_apart(f, first);
        self.drop_costly(f, first)
    }

    /// Returns whether the window has packs.
    pub fn find(&mut self, f: &Func, set: &LaneSet) -> bool {
        self.npacks = 0;
        for at in 0..self.len {
            self.pack_of[at % WINDOW] = NONE;
            self.packed_uses[at % WINDOW] = 0;
        }
        let wide = self.find_of(f, set, LANES);
        let narrow = self.find_of(f, set, 2);
        let fields = self.find_fields(f);
        let sums = self.find_sums(f, set);
        wide || narrow || fields || sums
    }

    fn find_sums(&mut self, f: &Func, set: &LaneSet) -> bool {
        let (first, tail) = (self.npacks, self.last_moves(f));
        for at in 0..tail {
            let mut lines = [NONE; LANES];
            let len = self.sums_from(f, tail, at, &mut lines);
            if len >= 2 && self.are_alike(f, set, lines, len) {
                self.grow(f, set, lines, len);
            }
        }
        self.drop_read_apart(f, first);
        self.drop_costly(f, first)
    }

    /// Adds the pairs that rise from loads among the lines that are left.
    pub fn find_risen(&mut self, f: &Func, set: &LaneSet) -> bool {
        let first = self.npacks;
        let mut mates = [NONE; WINDOW];
        self.find_mates(f, set, &mut mates);
        for at in 0..self.len {
            let mate = mates[at % WINDOW];
            if mate != NONE {
                let id = self.npacks;
                self.grow(f, set, [(at % WINDOW) as u16, mate, NONE, NONE], 2);
                let gathers = &mut self.packs[id % PACKS].gathers;
                *gathers = gathers.saturating_add(1);
            }
        }
        self.drop_inner_apart(f, first, &mates);
        self.drop_costly(f, first)
    }

    /// The same as `drop_read_apart`, but the last packs have paid for their readers.
    fn drop_inner_apart(&mut self, f: &Func, first: usize, last: &Mates) {
        for counter in 0..LANES {
            for id in first..self.npacks {
                let pack = self.packs[id % PACKS];
                let is_last = last[pack.lines[0] as usize % WINDOW] != NONE;
                if !pack.is_dropped && !is_last && self.is_read_apart(f, pack) {
                    self.drop_pack(id);
                }
            }
        }
    }

    fn are_alike(&self, f: &Func, set: &LaneSet, lines: [u16; LANES], len: u8) -> bool {
        let first = self.line(f, lines[0] as usize);
        for k in 1..LANES {
            if k < len as usize && !alike(f, set, first, self.line(f, lines[k] as usize)) {
                return false;
            }
        }
        true
    }

    /// Adds the packs of up to `most` lines that pay, and returns whether there are any.
    fn find_of(&mut self, f: &Func, set: &LaneSet, most: usize) -> bool {
        let first = self.npacks;
        for at in 0..self.len {
            if let Some(addr) = stored_at(f, self.line(f, at)) {
                if self.pack_of[at % WINDOW] == NONE && self.beside(f, addr, true) == NONE {
                    self.seed(f, set, at, most);
                }
            }
        }
        self.drop_read_apart(f, first);
        self.drop_costly(f, first)
    }
}
