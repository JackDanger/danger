// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds a test that tells the first turns of a loop from the rest, as `k == 0` or `k > 0` of a
//! counter that rises from 0. Once those turns are peeled, the range of the counter decides it.

ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Turns };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from Rattle.simplify.specs.Walk.Known use Ordered, k_of };

use crate::analyses::Analyses;
use crate::blocks::input_from;
use crate::ssa::roles::{Role, Roles};
use crate::unroll::counted::MAX_TRIPS;
use crate::unroll::peel::{Loop, Twins};
use crate::values::known;
use crate::values::known::{Known, Truth};
use crate::walk::state::Tables;
use ids::{Label, Run};
use machine::Width;
use mid::{BLOCKS, BinOp, Cond, Func, Inst, Operand, REGS, Reg, Term, Test};
use mid_func::operand::{reg, same};

/// The most first turns that a test may tell apart.
const MAX_TURNS: u64 = 2;

/// The most rows of a head that are read.
const MAX_ROWS: u32 = 24;

/// What a counter holds on all turns, and after the first ones.
#[derive(Clone, Copy)]
struct Counter {
    held: Reg,
    all: Known,
    rest: Known,
}

fn is_known(cond: Cond, w: Width, k: Known, bits: u64) -> bool
    requires { Ordered (k_of k) }
{
    let number = known::exactly(bits);
    let read = known::unsigned_if_positive(cond, w, k, number);
    !matches!(known::compare(read, w, k, number), Truth::Unknown)
}

impl Counter {
    fn decides(self, test: Test) -> bool
        requires { Ordered (k_of self.all) × Ordered (k_of self.rest) }
    {
        let Test::Int {
            cond,
            w,
            lhs: Operand::Reg { reg },
            rhs: Operand::Imm { bits },
        } = test
        else {
            return false;
        };
        reg.id == self.held.id
            && is_known(cond, w, self.rest, bits)
            && !is_known(cond, w, self.all, bits)
    }

    fn decides_pick(self, f: &Func, insts: Run) -> bool
        requires {
            Ordered (k_of self.all)
            × Ordered (k_of self.rest)
            × Good f.now
            × Within_ insts f.now.ninsts
        }
    {
        for row in insts.first..insts.first + insts.len {
            let inst = f.insts[row as usize];
            if let Inst::Select { test, .. } | Inst::Set { test, .. } = inst {
                if self.decides(test) {
                    return true;
                }
            }
        }
        false
    }
}

/// The number that each way into the loop moves to the phi register.
fn start_of(turns: &Loop, phi: Reg) -> Option<u64>
    requires { Turns turns.now }
{
    let g = &turns.analyses.graph;
    let mut start = None;
    for k in 0..g.npreds(turns.head) {
        let from = g.pred(turns.head, k);
        if !turns.has(from) {
            let Some(Operand::Imm { bits }) = input_from(turns.f, from, phi) else {
                return None;
            };
            if matches!(start, Some(first) if first != bits) {
                return None;
            }
            start = Some(bits);
        }
    }
    start
}

fn stays(turns: &Loop, to: Label) -> bool {
    (to.id as usize) < BLOCKS && turns.analyses.loops.is_in(turns.head, to)
}

/// Whether the head tests against a small number. Such a loop is left whole for unrolling.
fn ends_soon(turns: &Loop) -> bool {
    match turns.f.blocks[turns.head.id as usize % BLOCKS].term {
        Term::Branch {
            test: Test::Int {
                rhs: Operand::Imm { bits },
                ..
            },
            ..
        } => 0 < bits && bits <= MAX_TRIPS as u64,
        _ => false,
    }
}

/// Whether the loop has such a test of `held`, which is read from the phi register, if it rises to
/// `most`.
fn has_test(turns: &Loop, phi: Reg, held: Reg, most: u64) -> bool
    requires { Turns turns.now }
{
    let Some(start) = start_of(turns, phi) else {
        return false;
    };
    if start >= most || most - start <= MAX_TRIPS as u64 || ends_soon(turns) {
        return false;
    }
    let counter = Counter {
        held,
        all: known::range(start, most),
        rest: known::range(start + MAX_TURNS, most),
    };
    let (mut i, end) = (turns.first(), turns.end());
    while i < end {
        let b = turns.analyses.graph.order[i];
        let block = turns.f.blocks[b.id as usize];
        if let Term::Branch { test, yes, no } = block.term
            && counter.decides(test)
            && stays(turns, yes)
            && stays(turns, no)
        {
            return true;
        }
        if counter.decides_pick(turns.f, block.insts) {
            return true;
        }
        i = turns.after(i);
    }
    false
}

fn adds_in(f: &Func, insts: Run, held: Reg) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        if let Inst::Bin {
            op: BinOp::Add,
            lhs,
            rhs: Operand::Imm { bits: 1 },
            ..
        } = inst
            && same(lhs, reg(held))
        {
            return true;
        }
    }
    false
}

fn adds_one(turns: &Loop, held: Reg) -> bool
    requires { Turns turns.now }
{
    let (mut i, end) = (turns.first(), turns.end());
    while i < end {
        let b = turns.analyses.graph.order[i];
        if adds_in(turns.f, turns.f.blocks[b.id as usize].insts, held) {
            return true;
        }
        i = turns.after(i);
    }
    false
}

/// What the last walk saw of a counter's step. One that does not wrap leaves more than 0.
#[derive(Clone, Copy)]
enum Step {
    Rises,
    MayWrap,
}

fn is_told(turns: &Loop, phi: Reg, held: Reg, later: Known, step: Step) -> bool
    requires { Turns turns.now }
{
    match step {
        Step::Rises => {
            later.lo > 0 && has_test(turns, phi, held, later.hi) && turns.is_stepped(phi, held)
        }
        Step::MayWrap => {
            later.lo == 0 && has_test(turns, phi, held, i32::MAX as u64) && adds_one(turns, held)
        }
    }
}

/// Whether the loop holds no other, and has such a test of a counter with such a step.
fn has_counter(turns: &Loop, roles: &Roles, walked: &Tables, step: Step) -> bool
    requires { Turns turns.now }
{
    if turns.holds_loop() {
        return false;
    }
    let insts = turns.f.blocks[turns.head.id as usize].insts;
    for row in insts.first..insts.first + insts.len.min(MAX_ROWS) {
        let inst = turns.f.insts[row as usize];
        if let Inst::Move {
            dst,
            src: Operand::Reg { reg: phi },
        } = inst
            && let Role::Phi { block, nth, .. } = roles.of[phi.id as usize % REGS]
            && block.id == turns.head.id
            && walked.met_phi(nth)
            && is_told(turns, phi, dst, walked.phis.found_later(nth), step)
        {
            return true;
        }
    }
    false
}

pub fn tells_first_turns(turns: &Loop, roles: &Roles, walked: &Tables) -> bool
    requires { Turns turns.now }
{
    has_counter(turns, roles, walked, Step::Rises)
}

/// Whether some small loop would have such a test, if the last walk had seen its counter rise.
pub fn finds_hidden<'a>(
    f: &'a Func,
    analyses: &'a Analyses,
    roles: &Roles,
    walked: &Tables,
    twins: &mut Twins,
) -> bool
    requires { Good f.now × Analyzed analyses.now f.now }
{
    twins.clear(f);
    for i in 0..analyses.graph.norder {
        let head = analyses.graph.order[i];
        let turns = Loop { f, analyses, head };
        if analyses.loops.is_head[head.id as usize]
            && turns.may_be_copied(twins)
            && has_counter(&turns, roles, walked, Step::MayWrap)
        {
            return true;
        }
    }
    false
}
