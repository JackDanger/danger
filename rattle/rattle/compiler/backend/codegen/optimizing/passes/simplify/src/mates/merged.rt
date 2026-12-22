// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words that are only copied, and that go through joins on their way.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use crate::mates::copied::Place;
use crate::mates::joints::{Joint, joint_of};
use crate::mates::{Seat, Tables, is_phi, line, next_line};
use crate::ssa::roles::{Role, Roles};
use ids::Run;
use mid::{Addr, Base, BinOp, Func, Index, Inst, Operand, REGS, Reg};
use mid_flow::loops::Loops;
use mid_func::operand;

/// The most joins on the way.
const MAX_JOINS: u32 = 4;

#[derive(Clone, Copy)]
struct Two {
    low: Reg,
    high: Reg,
}

/// Two phi registers of one block, and what the block moves them to.
#[derive(Clone, Copy)]
struct Join {
    phis: Two,
    results: Two,
}

fn join_of(roles: &Roles, phis: Two) -> Option<Join> {
    let Role::Phi { block, result, .. } = roles.of[phis.low.id as usize % REGS] else {
        return None;
    };
    let Role::Phi {
        block: other,
        result: high,
        ..
    } = roles.of[phis.high.id as usize % REGS]
    else {
        return None;
    };
    let results = Two { low: result, high };
    (block.id == other.id).then_some(Join { phis, results })
}

/// How a word goes through joins.
#[derive(Clone, Copy)]
pub struct Flow {
    /// The phi register that the first move takes it to.
    pub to_phi: Option<u32>,
    /// The words that may sit above and below it.
    pub above: Option<u32>,
    pub below: Option<u32>,
    /// How many moves take it to `to_phi`, or, of a phi register, how many write it.
    pub moves: u8,
    /// Of a phi register, how many of those cost little in any seat, and how many bring a word
    /// whose mate goes to `above`, or to `below`.
    pub free: u8,
    pub as_low: u8,
    pub as_high: u8,
    /// It holds nothing that was computed.
    pub is_blank: bool,
    /// It is computed from what is stored, as the place of a stack's top is from its length, or it
    /// is loaded from such a place.
    pub is_kept: bool,
    pub is_computed: bool,
}

pub const STILL: Flow = Flow {
    to_phi: None,
    above: None,
    below: None,
    moves: 0,
    free: 0,
    as_low: 0,
    as_high: 0,
    is_blank: false,
    is_kept: false,
    is_computed: false,
};

/// Counts a way whose other word goes to `mate`, if those before it agree.
fn add_way(agreed: &mut Option<u32>, count: &mut u8, mate: Option<u32>) {
    if agreed.is_none() || *agreed == mate {
        *agreed = mate;
        *count = count.saturating_add(1);
    }
}

impl Tables {
    fn flow(&self, r: Reg) -> Flow {
        self.word(r).flow
    }

    fn flow_mut(&mut self, r: Reg) -> &mut Flow {
        &mut self.words[r.id as usize % REGS].flow
    }

    pub(super) fn note_input(&mut self, phi: Reg, src: Operand) {
        let flow = self.flow_mut(phi);
        flow.moves = flow.moves.saturating_add(1);
        if let Operand::Reg { reg } = src {
            let flow = self.flow_mut(reg);
            if flow.to_phi.is_none() || flow.to_phi == Some(phi.id) {
                flow.to_phi = Some(phi.id);
                flow.moves = flow.moves.saturating_add(1);
            }
        }
    }

    /// Whether only moves, and stores of both side by side, read the two.
    fn go_together(&self, two: Two) -> bool {
        let (x, y) = (self.word(two.low), self.word(two.high));
        let are_paired = x.above == Some(two.high.id) && x.pairs == x.stores;
        !x.is_plain
            && !y.is_plain
            && x.copied_at.is_none()
            && y.copied_at.is_none()
            && x.stores == y.stores
            && (x.stores == 0 || are_paired)
    }

    /// The phi register to which all moves of the word go.
    fn phi_of(&self, r: Reg) -> Option<Reg> {
        let word = self.word(r);
        let (moves, id) = (word.flow.moves, word.flow.to_phi?);
        (moves > 0 && moves == word.mixes).then_some(Reg { id })
    }

    fn next_join(&self, roles: &Roles, two: Two) -> Option<Join> {
        let (low, high) = (self.phi_of(two.low)?, self.phi_of(two.high)?);
        join_of(roles, Two { low, high })
    }

    /// Whether the two go through joins to where they are stored. With `all_ways`, every way into
    /// those joins has to suit the pair.
    fn reach_stores(&self, roles: &Roles, from: Two, all_ways: bool) -> bool {
        let mut two = from;
        for counter in 0..MAX_JOINS {
            let Some(join) = self.next_join(roles, two) else {
                return false;
            };
            if !self.go_together(two) || (all_ways && !self.is_ready(join.phis)) {
                return false;
            }
            two = join.results;
            let (x, y) = (self.word(two.low), self.word(two.high));
            if x.mixes == 0 && y.mixes == 0 {
                return x.stores > 0 && self.go_together(two);
            }
        }
        false
    }

    /// The neighboring words that the two lines load, if joins take them to stores.
    fn merged_loads(&self, roles: &Roles, first: Inst, second: Inst) -> Option<Two> {
        let Joint::Loads = joint_of(first, second) else {
            return None;
        };
        let (Inst::Load { dst: low, .. }, Inst::Load { dst: high, .. }) = (first, second) else {
            return None;
        };
        let two = Two { low, high };
        self.reach_stores(roles, two, false).then_some(two)
    }

    fn load_merged(&self, roles: &Roles, first: Inst, second: Inst) -> bool {
        self.merged_loads(roles, first, second).is_some()
    }

    pub(super) fn has_merge(&self, f: &Func, roles: &Roles, insts: Run) -> bool
        requires { Sized f.now × Within_ insts f.now.ninsts }
    {
        let end = insts.first + insts.len;
        for row in insts.first..end {
            if let Inst::Load { .. } = line(f, row) {
                let next = next_line(f, row + 1, end);
                if next < end && self.load_merged(roles, line(f, row), line(f, next)) {
                    return true;
                }
            }
        }
        false
    }

    fn is_ready(&self, phis: Two) -> bool {
        let (x, y) = (self.flow(phis.low), self.flow(phis.high));
        x.above == Some(phis.high.id)
            && y.below == Some(phis.low.id)
            && x.as_low.saturating_add(x.free) == x.moves
            && y.as_high.saturating_add(y.free) == y.moves
    }

    fn note_two(&mut self, two: Two) {
        self.flow_mut(two.low).above = Some(two.high.id);
        self.flow_mut(two.high).below = Some(two.low.id);
    }

    /// What a join gives goes on to the next, if every way in suited the pair.
    fn note_results(&mut self, roles: &Roles, low: Reg) {
        let Some(id) = self.flow(low).above else {
            return;
        };
        let high = Reg { id };
        let phis = Two { low, high };
        if self.is_ready(phis) {
            if let Some(join) = join_of(roles, phis) {
                self.note_two(join.results);
            }
        }
    }

    fn note_way(&mut self, phi: Reg, src: Operand) {
        let from = match src {
            Operand::Reg { reg } if !self.flow(reg).is_blank => self.flow(reg),
            _ => {
                let flow = self.flow_mut(phi);
                flow.free = flow.free.saturating_add(1);
                return;
            }
        };
        if let Some(id) = from.above {
            let mate = self.flow(Reg { id }).to_phi;
            let flow = self.flow_mut(phi);
            add_way(&mut flow.above, &mut flow.as_low, mate);
        }
        if let Some(id) = from.below {
            let mate = self.flow(Reg { id }).to_phi;
            let flow = self.flow_mut(phi);
            add_way(&mut flow.below, &mut flow.as_high, mate);
        }
    }

    fn is_kept_word(&self, a: Operand) -> bool {
        match a {
            Operand::Reg { reg } => self.word(reg).stores > 0 || self.flow(reg).is_kept,
            Operand::Imm { .. } => false,
        }
    }

    /// A count that is lowered and stored names the same place as what it is lowered to.
    fn note_kept(&mut self, op: BinOp, dst: Reg, lhs: Operand, rhs: Operand) {
        self.flow_mut(dst).is_kept = self.is_kept_word(lhs) || self.is_kept_word(rhs);
        if let (Operand::Reg { reg }, Operand::Imm { bits }) = (lhs, rhs) {
            let lowers = op == BinOp::Sub || (op == BinOp::Add && bits >> 31 != 0);
            self.flow_mut(reg).is_kept |= lowers && self.word(dst).stores > 0;
        }
    }

    fn is_kept_place(&self, addr: Addr) -> bool {
        let by_base = matches!(addr.base, Base::Reg { reg } if self.flow(reg).is_kept);
        by_base
            || matches!(addr.index, Index::Scaled { reg, .. } if self.is_kept_word(operand::reg(reg)))
    }

    /// Whether the words may be the top of a stack, or else nothing. They were probably just
    /// stored one by one, and a load of both would wait for those stores to reach the cache.
    fn may_be_top(&self, roles: &Roles, two: Two) -> bool {
        let Some(join) = self.next_join(roles, two) else {
            return false;
        };
        let phi = self.flow(join.phis.low);
        self.flow(two.low).is_kept && phi.as_low == self.flow(two.low).moves
    }

    /// Whether the row stores a word that goes alone where an element of the same stride has the
    /// two words at `from`.
    fn stores_alone(&self, inst: Inst, from: Addr) -> bool {
        let Inst::Store { addr, src, .. } = inst else {
            return false;
        };
        let (Index::Scaled { scale, .. }, Index::Scaled { scale: other, .. }) = (
            addr.index, from.index,
        ) else {
            return false;
        };
        let off = addr.disp as i64 - from.disp as i64;
        let is_alone = matches!(src, Operand::Reg { reg } if self.goes_alone_always(reg));
        scale as u8 == other as u8 && 0 <= off && off < 16 && is_alone
    }

    /// Whether a loop round the block stores such words.
    fn is_stored_alone(&self, f: &Func, loops: &Loops, depth: u8, from: Addr) -> bool
        requires { Good f.now }
    {
        for b in 0..f.nblocks {
            if depth <= loops.depth[b] && self.any_stores_alone(f, f.blocks[b].insts, from) {
                return true;
            }
        }
        false
    }

    fn any_stores_alone(&self, f: &Func, rows: Run, from: Addr) -> bool
        requires { Sized f.now × Within_ rows f.now.ninsts }
    {
        for row in rows.first..rows.first + rows.len {
            if self.stores_alone(line(f, row), from) {
                return true;
            }
        }
        false
    }

    pub(super) fn note_computed(&mut self, inst: &Inst) {
        if let Inst::Bin { dst, .. } | Inst::Un { dst, .. } | Inst::Zext { dst, .. } = *inst {
            self.flow_mut(dst).is_computed = true;
        }
    }

    fn goes_alone_always(&self, r: Reg) -> bool {
        self.word(r).is_plain || self.flow(r).is_computed
    }

    fn note_loads(&mut self, f: &Func, loops: &Loops, roles: &Roles, at: Place, row: u32, next: u32)
        requires { Good f.now × Within_ at.rows f.now.ninsts }
    {
        let (first, second) = (line(f, row), line(f, next));
        let (Some(two), Inst::Load { addr, .. }) = (self.merged_loads(roles, first, second), first)
        else {
            return;
        };
        let is_scanned = at.depth > 0 && self.has_scans();
        let waits = is_scanned && self.is_stored_alone(f, loops, at.depth, addr);
        self.scans = self.scans.saturating_add(waits as u32);
        if !waits && self.suits_place(f, loops, at, addr) {
            self.note_two(two);
            self.flow_mut(two.low).is_kept = self.is_kept_place(addr);
        }
    }

    fn note_block(&mut self, f: &Func, loops: &Loops, roles: &Roles, at: Place)
        requires { Good f.now × Within_ at.rows f.now.ninsts }
    {
        let end = at.rows.first + at.rows.len;
        for row in at.rows.first..end {
            match line(f, row) {
                Inst::Move { dst, src } if is_phi(roles, dst) => self.note_way(dst, src),
                Inst::Move {
                    src: Operand::Reg { reg },
                    ..
                } => self.note_results(roles, reg),
                Inst::Bin {
                    op,
                    dst,
                    lhs,
                    rhs,
                    ..
                } => self.note_kept(op, dst, lhs, rhs),
                Inst::Lea { dst, addr } => self.flow_mut(dst).is_kept = self.is_kept_place(addr),
                Inst::Havoc { dst } => self.flow_mut(dst).is_blank = true,
                Inst::Load { .. } => {
                    let next = next_line(f, row + 1, end);
                    if next < end {
                        self.note_loads(f, loops, roles, at, row, next);
                    }
                }
                _ => {}
            }
        }
    }

    /// Counts the ways into joins that suit a pair. A block comes after those that lead to it, but
    /// for loops.
    pub(super) fn note_flows(&mut self, f: &Func, a: &Analyses, roles: &Roles)
        requires { Good f.now × Analyzed a.now f.now }
    {
        for i in 0..a.graph.norder {
            let b = a.graph.order[i].id as usize;
            let (rows, depth) = (f.blocks[b].insts, a.loops.depth[b]);
            self.note_block(f, &a.loops, roles, Place { rows, depth });
        }
    }

    fn are_unseated(&self, two: Two) -> bool {
        matches!(
            (self.seat(two.low), self.seat(two.high)),
            (Seat::Own, Seat::Own)
        )
    }

    /// Whether the joins on the way are free to take the two as mates, or already do.
    fn may_pass(&self, roles: &Roles, from: Two) -> bool {
        let mut two = from;
        for counter in 0..MAX_JOINS {
            let Some(join) = self.next_join(roles, two) else {
                return true;
            };
            if self.are_mates(join.phis.low, join.phis.high) {
                return true;
            }
            if !self.are_unseated(join.phis) || !self.are_unseated(join.results) {
                return false;
            }
            two = join.results;
        }
        true
    }

    /// Seats two loaded words, and what they go through. Returns whether it did.
    pub(super) fn seat_merged(&mut self, roles: &Roles, low: Reg, high: Reg) -> bool {
        let mut two = Two { low, high };
        if self.flow(low).above != Some(high.id)
            || !self.has_room()
            || !self.are_unseated(two)
            || !self.reach_stores(roles, two, true)
            || !self.may_pass(roles, two)
            || self.may_be_top(roles, two)
        {
            return false;
        }
        self.join(low, high);
        for counter in 0..MAX_JOINS {
            let Some(join) = self.next_join(roles, two) else {
                return true;
            };
            if !self.are_unseated(join.phis) || !self.has_room() {
                return true;
            }
            self.join(join.phis.low, join.phis.high);
            self.join(join.results.low, join.results.high);
            two = join.results;
        }
        true
    }
}
