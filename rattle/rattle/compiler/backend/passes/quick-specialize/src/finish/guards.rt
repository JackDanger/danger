// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the calls that inlining removes, so that their callees aren't finished for nothing.
//!
//! A guard is a call with no operands that gives a truth value, or a value whose variant is tested.
//! A trial walk that inlines only such calls shows which others are left.

ghost { from Rattle.specializer.specs.Internal.Core use core_of };
ghost { from Rattle.specializer.specs.Internal.Graph use Goes };
ghost { from Rattle.specializer.specs.Internal.Links use IsReadyToWalk };
ghost { from Rattle.specializer.specs.Internal.Ready use ServesOpen };
ghost { from Rattle.specializer.specs.Internal.Results use Adjusts, GoesFrom, IsHeld };
ghost { from Rattle.specializer.specs.Lending use LendsMore };
ghost { from Rattle.specializer.specs.Valid.Lender use IsValidLender };

use super::{Visit, finish, finish_small, put_visit, set_plan};
use crate::Specializer;
use crate::code::{Code, Op, Store};
use crate::graph::{Graph, Plan, RecordId};
use crate::lender::Lender;
use crate::table::NONE;
use crate::terms::{BOOL, TermId};

/// The code was the last to be stored, from `first` on.
#[never_panics]
pub(crate) fn has_guard(store: &Store<'_>, code: &Code, first: u32) -> bool {
    let mut follows_call = false;
    for index in first..store.instructions.len() {
        let it = store.instructions.item(index);
        let reads_last = it.a.wrapping_add(code.instructions.start).wrapping_add(1) == index;
        let takes_nothing = matches!(it.op, Op::Call) & (it.b == 0);
        let tests_call = follows_call & reads_last & matches!(it.op, Op::VariantOf);
        if takes_nothing & (it.ty == BOOL) | tests_call {
            return true;
        }
        follows_call = takes_nothing;
    }
    false
}

/// Any walk inlines it. What becomes of one in a cycle depends on where the cycle was entered.
#[never_panics]
pub(super) fn is_sure_guard(g: &Graph<'_>, id: RecordId) -> bool
    requires { id < length g.now.records }
{
    let plan = g.plan(id);
    let is_alone = (plan.reaches == NONE) & (plan.cycle == NONE);
    plan.takes_nothing & is_alone & (plan.cost <= g.policy.tiny_size)
}

#[never_panics]
pub(super) fn try_visited<level l>(s: &mut Specializer<'_>, visit: Visit)
where
    l >= 1,
    logic l
    requires held {
        (visit.«record» < length s.old.graph.records)
        × IsHeld (core_of s.old)
        × (s.old.lasting ≡ None)
    }
    requires ready { IsReadyToWalk s.old.b.terms s.old.graph.records visit.«record» }
    ensures goes { GoesFrom s.old s.new visit.«record» }
    ensures more { length s.old.graph.records ≤ length s.new.graph.records }
{
    try_guards(s, visit.record);
    let next = Visit {
        next_edge: s.graph.plan(visit.record).edges.start,
        is_before_trial: false,
        ..visit
    };
    let own = s.graph.visits.len();
    put_visit(&mut s.graph, own, next);
}

/// For a function that isn't being finished.
#[never_panics]
pub(crate) fn try_alone<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    id: RecordId,
)
where
    l >= 1,
    logic l
    requires { (id < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    ensures goes { Goes lender.new s.old s.new λ _. ⊤ }
    ensures more { length s.old.graph.records ≤ length s.new.graph.records }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
{
    if !s.graph.plan(id).awaits_trial() {
        return;
    }
    finish_targets(s, lender, id, true);
    try_if_usable(s, lender, id);
}

/// Before the trial only its guards, and after it all that it didn't drop.
#[never_panics]
pub(super) fn finish_targets<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    id: RecordId,
    is_before_trial: bool,
)
where
    l >= 1,
    logic l
    requires { (id < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    ensures goes { Goes lender.new s.old s.new λ _. ⊤ }
    ensures more { length s.old.graph.records ≤ length s.new.graph.records }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
{
    let mut index = s.graph.plan(id).edges.start;
    while index < s.graph.edges.end_of(s.graph.plan(id).edges) {
        let target = s.graph.edge(index).target;
        let waits = is_before_trial & !s.graph.plan(target).takes_nothing;
        let is_passed = waits | s.graph.plan(id).drops(index);
        index += 1;
        if is_passed {
            continue;
        }
        finish_small(s, lender, target);
    }
}

/// Finishing its guards may have tried it.
#[never_panics]
fn try_if_usable<'s, level l>(s: &mut Specializer<'s>, _lender: &Lender<'_, 's, '_>, id: RecordId)
where
    l >= 1,
    logic l
    requires { (id < length s.old.graph.records) × ServesOpen _lender.now (core_of s.old) }
    ensures goes { Goes _lender.now s.old s.new λ _. ⊤ }
    ensures records { s.new.graph.records ≡ s.old.graph.records }
{
    let plan = s.graph.plan(id);
    if !s.graph.records.item(id).is_usable | plan.is_tried {
        return note_dropped(&mut s.graph, id, plan.dropped);
    }
    try_guards(s, id);
}

/// Its guards have been finished. The trial leaves only code that nothing uses.
#[never_panics]
fn try_guards<level l>(s: &mut Specializer<'_>, id: RecordId)
where
    l >= 1,
    logic l
    requires held {
        (id < length s.old.graph.records) × IsHeld (core_of s.old) × (s.old.lasting ≡ None)
    }
    requires ready { IsReadyToWalk s.old.b.terms s.old.graph.records id }
    ensures goes { GoesFrom s.old s.new id }
    ensures records { s.new.graph.records ≡ s.old.graph.records }
{
    let dropped = dropped_by(s, id);
    note_dropped(&mut s.graph, id, dropped);
}

#[never_panics]
fn note_dropped<level l>(g: &mut Graph<'_>, id: RecordId, dropped: u64)
where
    l >= 1,
    logic l
    requires { id < length g.old.records }
    ensures adjusts { Adjusts g.old g.new }
    ensures records { g.new.records ≡ g.old.records }
{
    let plan = Plan {
        is_tried: true,
        dropped,
        ..g.plan(id)
    };
    set_plan(g, id, plan);
}

/// Says whether it is a copy whose guards have yet to be looked for, and notes that they have.
#[never_panics]
pub(crate) fn comb<level l>(g: &mut Graph<'_>, id: RecordId) -> bool
where
    l >= 1,
    logic l
    requires { id < length g.old.records }
    ensures adjusts { Adjusts g.old g.new }
    ensures same { (g.new.records ≡ g.old.records) × (g.new.edges ≡ g.old.edges) }
{
    let (record, plan) = (g.records.item(id), g.plan(id));
    let is_combed = plan.is_combed | record.is_copied & record.is_explored;
    set_plan(g, id, Plan { is_combed, ..plan });
    is_combed & !plan.is_combed
}

#[never_panics]
fn dropped_by<level l>(s: &mut Specializer<'_>, id: RecordId) -> u64
where
    l >= 1,
    logic l
    requires held {
        (id < length s.old.graph.records) × IsHeld (core_of s.old) × (s.old.lasting ≡ None)
    }
    requires ready { IsReadyToWalk s.old.b.terms s.old.graph.records id }
    ensures goes { GoesFrom s.old s.new id }
    ensures records { s.new.graph.records ≡ s.old.graph.records }
{
    s.walker.is_trial = true;
    let tried = finish(s, id);
    s.walker.is_trial = false;
    match tried {
        Some(code) => dropped_edges(&s.b.store, &s.graph, id, &code),
        None => 0,
    }
}

/// A bit for each of the first edges, if the code doesn't call its target. Guards have none.
#[never_panics]
fn dropped_edges(store: &Store<'_>, g: &Graph<'_>, id: RecordId, code: &Code) -> u64
    requires is_record { id < length g.now.records }
    requires inside {
        code.now.instructions.start + code.now.instructions.len ≤ length store.now.instructions
    }
{
    let (edges, mut dropped, mut bit) = (g.plan(id).edges, 0u64, 1u64);
    for index in edges.start..g.edges.end_of(edges) {
        let target = g.edge(index).target;
        if !g.plan(target).takes_nothing && !calls(store, code, g.records.item(target).term) {
            dropped |= bit;
        }
        bit = bit.wrapping_shl(1) & !1;
    }
    dropped
}

#[never_panics]
fn calls(store: &Store<'_>, code: &Code, callee: TermId) -> bool
    requires {
        code.now.instructions.start + code.now.instructions.len ≤ length store.now.instructions
    }
{
    for position in code.instructions.start..store.instructions.end_of(code.instructions) {
        let it = store.instructions.item(position);
        if matches!(it.op, Op::Other) || (matches!(it.op, Op::Call) && it.c == callee) {
            return true;
        }
    }
    false
}
