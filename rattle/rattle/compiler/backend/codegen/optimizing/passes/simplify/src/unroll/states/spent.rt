// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop that takes from a second range once a first is spent, as the iterator of a ring does. The
//! head tests a counter against a bound that stays, and one arm leaves the counter as it is. From
//! that arm on the test has one outcome, so the turns that follow get a loop without the other arm.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.simplify.specs.Bounds.Copying use Grew };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Turns };

use crate::analyses::climb::{Climb, Edge};
use crate::blocks::input_from;
use crate::branches::copies::redirect;
use crate::sink::dominates;
use crate::unroll::measure::def;
use crate::unroll::peel::{Loop, Twins};
use crate::unroll::states::{
    Change, State, StateWriters, enter, lead_by_turn, read_from, starts_way,
};
use crate::unroll::unswitch::close;
use check_reshape::Origin;
use ids::Label;
use mid::{BLOCKS, Func, Inst, Operand, REGS, Reg, Term, Test};
use mid_func::operand::{reg, same};

/// The most blocks and instructions of the loop, which is copied three times.
const MAX_COST: u32 = 60;

/// The edges that leave the arm that keeps the counter, and the arm that steps it.
#[derive(Drop)]
pub struct Spent {
    edges: Change,
    steps: Label,
}

fn is_written_in(turns: &Loop, w: &StateWriters, bound: Reg) -> bool
    requires { Turns turns.now }
{
    if let Inst::Nop = def(turns.f, w.rows, bound) {
        return false;
    }
    let (g, row) = (
        &turns.analyses.graph,
        w.rows.writer[bound.id as usize % REGS],
    );
    let (mut i, end) = (turns.first(), turns.end());
    while i < end {
        let insts = turns.f.blocks[g.order[i].id as usize].insts;
        if insts.first <= row && row - insts.first < insts.len {
            return true;
        }
        i = turns.after(i);
    }
    false
}

/// The edges by which the arm `keeps` hands the counter on, if all else comes from `steps`.
fn kept_past(
    turns: &Loop,
    w: &StateWriters,
    state: State,
    keeps: Label,
    steps: Label,
) -> Option<Change>
    requires { Turns turns.now }
{
    let g = &turns.analyses.graph;
    let mut edges = Change::none(turns.head);
    let mut ways = Climb::new();
    if !enter(g, w.roles, state.phi, &mut ways) {
        return None;
    }
    while let Some(Edge { from, to, value }) = ways.next(g) {
        if !turns.has(from) || dominates(turns.analyses, steps, from) {
            continue;
        }
        let input = input_from(turns.f, from, value.phi)?;
        let agrees = if dominates(turns.analyses, keeps, from) {
            same(input, reg(state.result)) && edges.note(from, to, 0)
        } else {
            enter(g, w.roles, read_from(turns.f, w.rows, input)?, &mut ways)
        };
        if !agrees {
            return None;
        }
    }
    if edges.len == 0 { None } else { Some(edges) }
}

pub fn found(turns: &Loop, w: &StateWriters, state: State) -> Option<Spent>
    requires { Turns turns.now }
{
    let block = turns.f.blocks[turns.head.id as usize];
    let Term::Branch {
        test: Test::Int {
            lhs,
            rhs: Operand::Reg { reg: bound },
            ..
        },
        yes,
        no,
    } = block.term
    else {
        return None;
    };
    if !same(lhs, reg(state.result)) || !starts_way(turns, yes) || !starts_way(turns, no) {
        return None;
    }
    if is_written_in(turns, w, bound) {
        return None;
    }
    if let Some(edges) = kept_past(turns, w, state, yes, no) {
        return Some(Spent { edges, steps: no });
    }
    let edges = kept_past(turns, w, state, no, yes)?;
    Some(Spent { edges, steps: yes })
}

/// Returns whether it copied.
pub fn split(
    turns: &Loop,
    spent: &Spent,
    out: &mut Func,
    origins: &mut [Origin],
    twins: &mut Twins,
    last: &mut Twins,
) -> bool
    requires { Turns turns.now × Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let to = spent.edges.to;
    if to.id >= BLOCKS as u32 || !turns.analyses.loops.is_in(turns.head, to) {
        return false;
    }
    if !turns.costs_at_most(twins, MAX_COST) {
        return false;
    }
    let arm = spent.steps.id as usize % BLOCKS;
    turns.copy_turn(out, origins, twins);
    close(turns, out, twins);
    let (second, own) = (twins.copy[turns.head.id as usize], twins.copy[arm]);
    // No run comes to this turn, which ends at the first loop's head. It goes once the walks have
    // decided the test.
    turns.copy_turn(out, origins, twins);
    if (second.id as usize) < out.nblocks {
        redirect(out, second, own, twins.copy[arm]);
    }
    lead_by_turn(turns, out, origins, last, &spent.edges, second);
    true
}
