// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Diamonds whose arms load from one place, or from two places at fixed distances from one base, as
//! a walk down a tree does. One load before the branch serves both arms, which can then be
//! flattened.

ghost { from Rattle.mid.specs.Grown use RowsGrew, Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid_flow.specs.Flow use Linked };
ghost { from Rattle.mid_flow.types use graph-Graph as Graph };
ghost { from Rattle.simplify.specs.Bounds.Copying use Distances, LoadIn, PlansFit };
ghost { from Rattle.simplify.specs.Flattening use Shaped };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use Seen };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::analyses::Analyses;
use crate::blocks::write_memory;
use crate::diamonds::checked::passes_anyway;
use crate::diamonds::costs::{MAX_COST, MAX_SELECTS, cost, selects};
use crate::diamonds::counting::{hand_on_flag, hands_on_place, tests_flag};
use crate::diamonds::maps::Maps;
use crate::diamonds::picking::is_better_predicted;
use crate::diamonds::{Diamond, Threaded, diamond_at, predicted};
use crate::edit;
use crate::motion::carried;
use crate::motion::carried::{Load, Plans};
use crate::ssa::roles::Roles;
use ids::{Class, Label, Run};
use machine::Scale;
use mid::{Addr, BLOCKS, Func, Index, Inst, Term, Test};
use mid_flow::graph::Graph;
use mid_func::build;
use mid_func::operand::{imm, same_addr, same_start};
use support::word;

/// The first load of the arm from row `from` on.
fn load_from(f: &Func, insts: Run, from: u32) -> Option<Load>
    requires { Good f.now × Within_ insts f.now.ninsts }
    ensures { LoadIn insts result }
{
    for at in from..insts.len {
        if let Inst::Load { w, dst, addr } = f.insts[(insts.first + at) as usize] {
            return Some(Load {
                at,
                w,
                dst,
                addr,
                class: f.classes[dst.id as usize],
                held: dst,
            });
        }
    }
    None
}

/// Whether a register can hold what the two addresses differ in.
pub fn differ_by_number(a: Addr, b: Addr) -> bool
    ensures { T result → Distances a b }
{
    match a.index {
        Index::None => same_start(a, b),
        Index::Scaled { .. } => false,
    }
}

/// A branch that picks a float is often kept, so floats are paired only from one place.
fn are_alike(a: Load, b: Load) -> bool {
    let apart = a.class == Class::Int && differ_by_number(a.addr, b.addr);
    a.w == b.w && a.class == b.class && (same_addr(a.addr, b.addr) || apart)
}

/// Whether the run has no load from row `from` on.
fn has_no_load(f: &Func, insts: Run, from: u32) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    match load_from(f, insts, from) {
        None => true,
        Some(_) => false,
    }
}

/// Whether each arm has one load, and the two are alike.
fn has_one_load_each(f: &Func, d: &Diamond) -> bool
    requires { Good f.now × Within_ d.now.yes.body f.now.ninsts × Within_ d.now.no.body f.now.ninsts }
{
    let (Some(a), Some(b)) = (load_from(f, d.yes.body, 0), load_from(f, d.no.body, 0)) else {
        return false;
    };
    are_alike(a, b) && has_no_load(f, d.yes.body, a.at + 1) && has_no_load(f, d.no.body, b.at + 1)
}

/// What the lines other than loads cost, as far as just past `MAX_COST`.
fn cost_of_rest(f: &Func, roles: &Roles, insts: Run) -> u32
    requires { Good f.now × Within_ insts f.now.ninsts }
    ensures { result ≤ 5 }
{
    let mut spent = 0;
    for first in insts.first..insts.first + insts.len {
        let inst = f.insts[first as usize];
        if let Inst::Load { .. } = inst {
            continue;
        }
        spent += cost(f, roles, Run { first, len: 1 });
        if spent > MAX_COST {
            return MAX_COST + 1;
        }
    }
    spent
}

fn is_worth(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    if let Test::Float { .. } = d.test {
        if !loads_alike(f, d) {
            return false;
        }
    }
    // A flag that the block loads seldom changes, so the branch is predicted.
    if tests_flag(d.test) && predicted::tests_load(f, f.blocks[d.from.id as usize].insts, d.test) {
        return false;
    }
    let rest = cost_of_rest(f, roles, d.yes.body) + cost_of_rest(f, roles, d.no.body);
    // What the arms load needs no select once one load serves both.
    has_one_load_each(f, d)
        && rest <= MAX_COST
        && selects(f, roles, d) <= MAX_SELECTS + 1
        && !is_better_predicted(f, roles, d)
}

/// Plans the load of both arms, for each such diamond at whose ends no copy starts. Returns whether
/// it planned any.
pub fn plan(f: &Func, g: &Graph, roles: &Roles, threaded: &Threaded, plans: &mut Plans) -> bool
    requires { Good f.now × Linked g.now × PlansFit plans.old }
    ensures { PlansFit plans.new }
{
    let mut any = false;
    for i in 0..g.norder {
        let from = g.order[i];
        if from.id as usize >= f.nblocks {
            continue;
        }
        let Some(d) = diamond_at(f, g, from) else {
            continue;
        };
        if !is_worth(f, roles, &d) || threaded.starts_at(&d) {
            continue;
        }
        if let Term::Branch { yes, no, .. } = f.blocks[from.id as usize].term {
            plans.of[yes.id as usize] = load_from(f, d.yes.body, 0);
            plans.of[no.id as usize] = load_from(f, d.no.body, 0);
            any = true;
        }
    }
    any
}

/// Whether each arm has one load, and from the same place.
fn loads_alike(f: &Func, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    if !has_one_load_each(f, d) {
        return false;
    }
    let Some(x) = load_from(f, d.yes.body, 0) else {
        return false;
    };
    let Some(y) = load_from(f, d.no.body, 0) else {
        return false;
    };
    same_addr(x.addr, y.addr)
}

/// Plans the load of both arms, for each diamond in a loop that `maps` names whose arms load from
/// one place. Returns whether it planned any.
pub fn plan_in_maps(f: &Func, a: &Analyses, maps: &Maps, plans: &mut Plans) -> bool
    requires { Good f.now × Seen a.now × PlansFit plans.old }
    ensures { PlansFit plans.new }
{
    let mut any = false;
    for i in 0..a.graph.norder {
        let from = a.graph.order[i];
        if from.id as usize >= f.nblocks || !maps.has(a, from) {
            continue;
        }
        let Some(d) = diamond_at(f, &a.graph, from) else {
            continue;
        };
        if !loads_alike(f, &d) {
            continue;
        }
        if let Term::Branch { yes, no, .. } = f.blocks[from.id as usize].term {
            plans.of[yes.id as usize] = load_from(f, d.yes.body, 0);
            plans.of[no.id as usize] = load_from(f, d.no.body, 0);
            any = true;
        }
    }
    any
}

/// A load of one arm, before any write, that the other arm makes too.
fn common_load(f: &Func, yes: Run, no: Run) -> Option<(Load, Load)>
    requires { Good f.now × Within_ yes f.now.ninsts × Within_ no f.now.ninsts }
{
    let mut from = 0;
    for counter in 0..MAX_LOADS {
        let one = load_from(f, yes, from)?;
        let mut next = 0;
        for counter in 0..MAX_LOADS {
            let Some(other) = load_from(f, no, next) else {
                break;
            };
            if one.w == other.w && one.class == other.class && same_addr(one.addr, other.addr) {
                return Some((one, other));
            }
            next = other.at + 1;
        }
        from = one.at + 1;
    }
    None
}

fn suits(f: &Func, yes: Run, no: Run, arm: Label, with_flag: bool) -> bool
    requires { Good f.now × Within_ yes f.now.ninsts × Within_ no f.now.ninsts }
{
    !with_flag || (hand_on_flag(f, yes, no) && hands_on_place(f, arm, false))
}

/// The most rows of an arm beside a check.
const MAX_ROWS: u32 = 6;

/// Whether both arms are short and one ends in a check, which may go first once they don't load.
fn has_check(f: &Func, a: &Analyses, test: Test, yes: Label, no: Label) -> bool {
    let rows = |b: Label| f.blocks[b.id as usize % BLOCKS].insts.len;
    rows(yes).max(rows(no)) <= MAX_ROWS
        && (passes_anyway(f, a, yes, test, true) || passes_anyway(f, a, no, test, false))
}

/// How many loads of each arm are compared.
const MAX_LOADS: u32 = 3;

/// Whether the block is to load for its arms.
fn is_fork(f: &Func, plans: &Plans, b: usize) -> bool
    requires { Good f.now × PlansFit plans.now × (b < f.now.nblocks) }
{
    match f.blocks[b].term {
        Term::Branch { yes, .. } => plans.of[yes.id as usize].is_some(),
        _ => false,
    }
}

/// Plans the load that both ways out of a branch in a loop make from one place, where only the
/// branch leads to them and, if `with_flag`, they hand on a flag and a place to store at. A block
/// waits while a load rises into it. Returns whether it planned any.
pub fn plan_common(f: &Func, a: &Analyses, plans: &mut Plans, with_flag: bool) -> bool
    requires { Good f.now × Seen a.now × PlansFit plans.old }
    ensures { PlansFit plans.new }
{
    let mut any = false;
    let mut left = a.graph.norder;
    while left > 0 {
        left -= 1;
        let from = a.graph.order[left].id as usize;
        if from >= f.nblocks || a.loops.depth[from] == 0 {
            continue;
        }
        let Term::Branch { test, yes, no } = f.blocks[from].term else {
            continue;
        };
        let (y, n) = (yes.id as usize, no.id as usize);
        if y == n || a.graph.npreds(yes) != 1 || a.graph.npreds(no) != 1 {
            continue;
        }
        let (first, second) = (f.blocks[y].insts, f.blocks[n].insts);
        if is_fork(f, plans, y) || is_fork(f, plans, n) {
            continue;
        }
        if write_memory(f, first) || write_memory(f, second) {
            continue;
        }
        if !suits(f, first, second, yes, with_flag) && !has_check(f, a, test, yes, no) {
            continue;
        }
        if let Some((one, other)) = common_load(f, first, second) {
            plans.of[y] = Some(one);
            plans.of[n] = Some(other);
            any = true;
        }
    }
    any
}

/// The address that is `yes` where the test holds, and else `no`.
fn push_choice(out: &mut Func, test: Test, yes: Addr, no: Addr) -> Addr
    requires { Sized out.old }
    ensures { Sized out.new × RowsGrew out.old out.new }
{
    if same_addr(yes, no) {
        return yes;
    }
    let dst = build::fresh(out, Class::Int);
    let distance = Inst::Select {
        test,
        dst,
        yes: imm(word::unsigned(yes.disp as i64)),
        no: imm(word::unsigned(no.disp as i64)),
    };
    build::push(out, distance);
    Addr {
        base: yes.base,
        index: Index::Scaled {
            reg: dst,
            scale: Scale::X1,
        },
        disp: 0,
    }
}

/// Gives the block the load of both its arms, if both are planned.
fn load_for_both(f: &Func, out: &mut Func, plans: &mut Plans, b: Label)
    requires { Good f.now × Sized out.old × PlansFit plans.old × (b.id < f.now.nblocks) }
    ensures { Sized out.new × PlansFit plans.new }
{
    let block = f.blocks[b.id as usize];
    let Term::Branch { test, yes, no } = block.term else {
        return;
    };
    let (Some(one), Some(other)) = (plans.of[yes.id as usize], plans.of[no.id as usize]) else {
        return;
    };
    let held = build::fresh(out, one.class);
    carried::hold(out, plans, yes.id as usize, one, held);
    carried::hold(out, plans, no.id as usize, other, held);
    build::start(out, b);
    edit::copy_insts(f, out, block.insts);
    let addr = push_choice(out, test, one.addr, other.addr);
    let load = Inst::Load {
        w: one.w,
        dst: held,
        addr,
    };
    build::push(out, load);
    build::end(out, b, block.term);
}

/// Moves the planned loads in `out`, a copy of `f`.
pub fn move_loads(f: &Func, out: &mut Func, plans: &mut Plans)
    requires { Good f.now × Sized out.old × PlansFit plans.old }
    ensures { Sized out.new × PlansFit plans.new }
{
    for b in 0..f.nblocks {
        load_for_both(f, out, plans, Label { id: b as u32 });
    }
}
