// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops that several counters end, as `zip` makes: each side has a counter and a way out. Where
//! the turn is one way through, `chain` in `vector` fuses the tests. Here the copies of an unrolled
//! loop run under one guard for each counter, so that the next walk decides their tests.

ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Listing };

use crate::analyses::Analyses;
use crate::blocks::input_from;
use crate::ssa::roles::Roles;
use crate::unroll::count::{Count, counted_at};
use crate::unroll::counted::{Guard, MAX_TRIPS, Part, Plan, Tables, fixed, guard_for};
use crate::unroll::measure::Measure;
use ids::{Label, Run};
use mid::{BLOCKS, Cond, Func, Operand, Reg, Term, Test};
use mid_func::operand::{is_imm, reg, same};
use support::word;

/// The most counters that get a guard beside the plan's own.
pub const MAX_SIDES: usize = 4;

/// Tests of further counters against numbers. The copies run where all hold.
#[derive(Clone, Copy)]
pub struct Sides {
    pub guards: [Guard; MAX_SIDES],
    pub len: usize,
}

pub const NONE: Sides = Sides {
    guards: [Guard::None; MAX_SIDES],
    len: 0,
};

/// What a side adds to the cost of a turn: its test, and the steps of its counter and its pointer.
/// A fast loop pays that once for all its copies.
const SIDE_COST: u32 = 4;

/// The most that the rest of a turn may cost for four copies, and for two.
const MAX_COST_FOR_FOUR: u32 = 44;

const MAX_COST_FOR_TWO: u32 = 90;

/// A loop that is copied whole is copied twice if it has this many turns.
const MIN_WHOLE_TURNS: u32 = 4;

/// The most that those turns may cost in all.
const MAX_WHOLE_COST: u32 = 400;

impl Sides {
    fn tests(&self, phi: Reg) -> bool {
        for k in 0..MAX_SIDES {
            if let Guard::Fixed {
                test: Test::Int { lhs, .. },
            } = self.guards[k]
            {
                if same(lhs, reg(phi)) {
                    return true;
                }
            }
        }
        false
    }

    /// Takes a test against a number, of a counter that has none yet.
    fn add(&mut self, phi: Reg, guard: Guard)
        requires { self.old.len ≤ 4 }
        ensures { self.new.len ≤ 4 }
    {
        if let Guard::Fixed { .. } = guard {
            if self.len < MAX_SIDES && !self.tests(phi) {
                self.guards[self.len] = guard;
                self.len += 1;
            }
        }
    }
}

/// A loop's blocks, with the head first.
#[derive(Clone, Copy)]
pub struct Turn<'a> {
    pub f: &'a Func,
    pub a: &'a Analyses,
    pub roles: &'a Roles,
    pub blocks: Run,
}

impl Turn<'_> {
    /// The count by which the nth block ends the loop.
    fn count(self, t: &Tables, nth: u32) -> Option<Count>
        requires { Listing self t.now × (nth < self.blocks.len) }
    {
        let b = t.members[(self.blocks.first + nth) as usize];
        counted_at(self.f, self.a, self.roles, t, self.blocks, b)
    }

    fn counted_exits(self, t: &Tables) -> u32
        requires { Listing self t.now }
    {
        let mut exits = 0;
        for k in 0..self.blocks.len {
            if self.count(t, k).is_some() {
                exits += 1;
            }
        }
        exits
    }

    /// Whether the edge stays in the loop at `head`.
    fn stays(self, head: Label, to: Label) -> bool {
        (to.id as usize) < BLOCKS && self.a.loops.is_in(head, to)
    }

    /// Whether some test keeps both arms in the loop.
    fn forks(self, t: &Tables) -> bool
        requires { Listing self t.now }
    {
        let head = t.members[self.blocks.first as usize];
        for k in 0..self.blocks.len {
            let b = t.members[(self.blocks.first + k) as usize];
            if let Term::Branch { yes, no, .. } = self.f.blocks[b.id as usize].term {
                if self.stays(head, yes) && self.stays(head, no) {
                    return true;
                }
            }
        }
        false
    }

    /// The count against a register, if one ends the loop. Only the plan's own guard can test such.
    fn own_count(self, t: &Tables, last: Count) -> Count
        requires { Listing self t.now }
    {
        for k in 0..self.blocks.len {
            if let Some(count) = self.count(t, k)
                && !is_imm(count.bound)
            {
                return count;
            }
        }
        last
    }

    /// The guards for so many turns, of the counters other than `own`.
    pub fn others(self, t: &Tables, own: Reg, copies: u32) -> Sides
        requires { Listing self t.now }
        ensures { result.len ≤ 4 }
    {
        let mut sides = NONE;
        for k in 0..self.blocks.len {
            if let Some(count) = self.count(t, k) {
                if count.phi.id != own.id {
                    sides.add(count.phi, guard_for(self.f, t, count, copies));
                }
            }
        }
        sides
    }

    /// How many turns a fast loop takes at a time, or 0 unless counters alone end the loop, several
    /// of them, and its turn forks.
    pub fn copies(self, t: &Tables, m: Measure, own: Reg) -> u32
        requires { Listing self t.now }
    {
        if m.exits < 2 || !self.forks(t) || m.exits != self.counted_exits(t) {
            return 0;
        }
        let more = self.others(t, own, 2).len as u32;
        if more == 0 {
            return 0;
        }
        let rest = m.cost.saturating_sub(SIDE_COST * more);
        if rest <= MAX_COST_FOR_FOUR {
            4
        } else if rest <= MAX_COST_FOR_TWO {
            2
        } else {
            0
        }
    }

    /// How many items the shortest side of a known length has, or `u64::MAX` if there is none.
    fn known_items(self, t: &Tables, plan: &Plan) -> u64
        requires { Listing self t.now × (plan.now.entry.id < self.f.now.nblocks) }
    {
        let mut items = u64::MAX;
        for k in 0..self.blocks.len {
            let Some(count) = self.count(t, k) else {
                continue;
            };
            let (Some(start), Operand::Imm { bits: end }) = (
                start_of(self.f, plan, count),
                count.bound,
            ) else {
                continue;
            };
            if count.step == 1 && start < end {
                items = items.min(end - start);
            } else if count.step == u64::MAX && end < start {
                items = items.min(start - end);
            }
        }
        items
    }

    /// For a plan that copies every turn, the guards under which each side of an unknown length has
    /// as many items as the shortest known one.
    pub fn as_long(self, t: &Tables, plan: &Plan, m: Measure) -> Sides
        requires { Listing self t.now × (plan.now.entry.id < self.f.now.nblocks) }
    {
        let mut sides = NONE;
        if plan.copies < MIN_WHOLE_TURNS || m.cost.saturating_mul(plan.copies) > MAX_WHOLE_COST {
            return sides;
        }
        let items = self.known_items(t, plan);
        if items > MAX_TRIPS as u64 {
            return sides;
        }
        for k in 0..self.blocks.len {
            let Some(count) = self.count(t, k) else {
                continue;
            };
            if counts_rest(count) && starts_unknown(self.f, plan, count) {
                let least = word::mul(items, word::neg(count.step));
                sides.add(count.phi, fixed(Cond::Ugt, count, word::sub(least, 1)));
            }
        }
        sides
    }
}

/// Whether the counter holds what a side has left, which ends once that is less than a step.
fn counts_rest(count: Count) -> bool {
    match count.bound {
        Operand::Imm { bits } => count.goes_down() && bits <= word::neg(count.step),
        Operand::Reg { .. } => false,
    }
}

/// The number with which the counter enters the loop.
fn start_of(f: &Func, plan: &Plan, count: Count) -> Option<u64>
    requires { Good f.now × (plan.now.entry.id < f.now.nblocks) }
{
    match input_from(f, plan.entry, count.phi) {
        Some(Operand::Imm { bits }) => Some(bits),
        _ => None,
    }
}

fn starts_unknown(f: &Func, plan: &Plan, count: Count) -> bool
    requires { Good f.now × (plan.now.entry.id < f.now.nblocks) }
{
    matches!(input_from(f, plan.entry, count.phi), Some(Operand::Reg { .. }))
}

/// The plan of a fast loop with a guard for each counter that ends the loop, if it suits one.
pub fn plan(turn: Turn, t: &Tables, entry: Label, m: Measure, last: Count) -> Option<Plan>
    requires { Listing turn t.now }
{
    let count = turn.own_count(t, last);
    let copies = turn.copies(t, m, count.phi);
    if copies == 0 {
        return None;
    }
    let guard = guard_for(turn.f, t, count, copies);
    if let Guard::None = guard {
        return None;
    }
    Some(Plan {
        entry,
        blocks: turn.blocks,
        copies,
        guard,
        part: Part::Whole,
        sides: turn.others(t, count.phi, copies),
    })
}
