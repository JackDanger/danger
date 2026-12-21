// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finishes each small function before its callers, which may inline it.
//!
//! A cycle of small functions waits until one of them is taken out (`cycles.rt`). What is still in
//! a cycle then isn't inlined. So no code depends on where the search began.

ghost { from Rattle.specializer.specs.Internal.Codes use AreKnown };
ghost { from Rattle.specializer.specs.Internal.Core use core_of };
ghost { from Rattle.specializer.specs.Internal.Graph use CanOpen, Goes, LastsWhole, Steps };
ghost { from Rattle.specializer.specs.Internal.Links use IsReadyToWalk };
ghost { from Rattle.specializer.specs.Internal.Ready use ServesOpen };
ghost {
  from Rattle.specializer.specs.Internal.Results use
    Adjusts, CanFinish, CanInline, Finishes, GoesFrom, GoesIf, IsFinishedCode, IsHeld, IsIndexed,
    KeepsFinished, TakesVisit, Visits, WritesMore
};
ghost { from Rattle.specializer.specs.Internal.Terms.Table use HasRecord };
ghost {
  from Rattle.specializer.specs.Internal.Walking use
    AreRecorded, Inlines, IsSetToRecall, RecallsValues
};
ghost { from Rattle.specializer.specs.Lending use LendsMore };
ghost { from Rattle.specializer.specs.Valid.Lender use IsValidLender };
ghost { from RattleLemmas.Options use IfSome };

use crate::builder::Builder;
use crate::code::{Code, Instruction, Op};
use crate::graph::{Graph, Plan, Record, RecordId};
use crate::lender::Lender;
use crate::policy::ROOM_PER_CALL;
use crate::policy::inlining::{Cost, NEVER, cost_of, inlinable, room_left};
use crate::sweep::tails::ends_at_join;
use crate::table::{NONE, Span, Table};
use crate::terms::{Environment, SCALAR_COUNT, TermId, Terms, evaluate};
use crate::walk::Walker;
use crate::{Specializer, graph, targets, walk};
use base::Name;

mod cycles;
pub(crate) mod guards;

/// A function whose callees are being finished.
#[derive(Clone, Copy)]
pub struct Visit {
    record: RecordId,
    /// Where it is in `open`.
    position: u32,
    next_edge: u32,
    /// The least position that its callees reach.
    least: u32,
    /// Its guards are finished first, for a trial walk.
    is_before_trial: bool,
}

/// `None` if the code would be too large.
#[never_panics]
pub(crate) fn write<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    id: RecordId,
) -> Option<Code>
where
    l >= 1,
    logic l
    requires serves { (id < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    requires can { CanFinish (core_of s.old) id }
    ensures code {
        Finishes (CanOpen lender.new (core_of s.old)) (core_of s.old) (core_of s.new) id result
    }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
{
    finish_small(s, lender, id);
    let code = s.graph.records.item(id).code;
    if code != NONE {
        return Some(s.graph.codes.item(code));
    }

    targets::choose_targets(s, lender, id);
    finish_callees(s, lender, id);

    // Nothing will refer to a large function's code.
    s.lasting = Some((s.b.store.instructions.len(), s.b.store.lists.len()));
    finish(s, id)
}

/// All that `write` does before it walks the function.
#[never_panics]
pub(crate) fn prepare<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    id: RecordId,
)
where
    l >= 1,
    logic l
    requires serves { (id < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    requires can { CanFinish (core_of s.old) id }
    ensures goes { Goes lender.new s.old s.new λ _. ⊤ }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
    ensures ready { IsReadyToWalk s.new.b.terms s.new.graph.records id }
{
    finish_small(s, lender, id);
    targets::choose_targets(s, lender, id);
    if s.graph.records.item(id).code != NONE {
        return;
    }
    finish_callees(s, lender, id);
}

/// The rest of `write`. The latest code stays, and this lasts as long as that.
#[never_panics]
pub(crate) fn write_prepared<level l>(s: &mut Specializer<'_>, id: RecordId) -> Option<Code>
where
    l >= 1,
    logic l
    requires held { IsHeld (core_of s.old) }
    requires ready { IsReadyToWalk s.old.b.terms s.old.graph.records id }
    ensures records { s.new.graph.records ≡ s.old.graph.records }
    ensures code { WritesMore (core_of s.old) (core_of s.new) id result }
{
    let code = s.graph.records.item(id).code;
    if code != NONE {
        return Some(s.graph.codes.item(code));
    }
    let lasting = s.lasting;
    s.lasting = None;
    let code = finish(s, id);
    s.lasting = lasting;
    code
}

#[never_panics]
fn finish_callees<'s, level l>(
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
    guards::try_alone(s, lender, id);
    guards::finish_targets(s, lender, id, false);
}

#[never_panics]
pub(crate) fn drop_latest<level l>(s: &mut Specializer<'_>)
where
    l >= 1,
    logic l
    ensures is_open { s.new.lasting ≡ None }
    ensures steps { Steps (core_of s.old) (core_of s.new) λ _. ⊤ }
    ensures records { s.new.graph.records ≡ s.old.graph.records }
{
    if let Some((instructions, lists)) = s.lasting.take() {
        s.b.store.instructions.truncate(instructions);
        s.b.store.lists.truncate(lists);
    }
}

#[never_panics]
fn finish_small<'s, level l>(s: &mut Specializer<'s>, lender: &mut Lender<'_, 's, '_>, id: RecordId)
where
    l >= 1,
    logic l
    requires { (id < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    ensures goes { Goes lender.new s.old s.new λ _. ⊤ }
    ensures more { length s.old.graph.records ≤ length s.new.graph.records }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
{
    // It isn't finished by a search that breaks its cycle.
    while enter(s, lender, id) {
        finish_visits(s, lender);
    }
}

#[never_panics]
fn finish_visits<'s, level l>(s: &mut Specializer<'s>, lender: &mut Lender<'_, 's, '_>)
where
    l >= 1,
    logic l
    requires { ServesOpen lender.old (core_of s.old) }
    ensures goes { Goes lender.new s.old s.new λ _. ⊤ }
    ensures more { length s.old.graph.records ≤ length s.new.graph.records }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
{
    while let Some(visit) = take_visit(&mut s.graph) {
        go_on(s, lender, visit);
    }
}

#[never_panics]
fn take_visit<level l>(g: &mut Graph<'_>) -> Option<Visit>
where
    l >= 1,
    logic l
    ensures takes { TakesVisit g.old g.new result }
    ensures is_record { IfSome result λ it. it.«record» < length g.new.records }
    ensures records { g.new.records ≡ g.old.records }
{
    g.visits.pop()
}

/// It comes after the first `position` visits, in place of any others.
#[inline(always)]
#[never_panics]
fn put_visit<level l>(g: &mut Graph<'_>, position: u32, visit: Visit)
where
    l >= 1,
    logic l
    requires { visit.«record» < length g.old.records }
    ensures visits { Visits g.old g.new visit.«record» }
    ensures records { g.new.records ≡ g.old.records }
{
    g.visits.truncate(position);
    g.visits.push(visit);
}

#[never_panics]
fn set_plan<level l>(g: &mut Graph<'_>, id: RecordId, plan: Plan)
where
    l >= 1,
    logic l
    requires {
        (id < length g.old.records) × (plan.edges.start + plan.edges.len ≤ length g.old.edges)
    }
    ensures adjusts { Adjusts g.old g.new }
    ensures records { g.new.records ≡ g.old.records }
    ensures edges { g.new.edges ≡ g.old.edges }
{
    g.plans.set(id, plan);
}

#[never_panics]
fn go_on<'s, level l>(s: &mut Specializer<'s>, lender: &mut Lender<'_, 's, '_>, visit: Visit)
where
    l >= 1,
    logic l
    requires serves {
        (visit.«record» < length s.old.graph.records) × ServesOpen lender.old (core_of s.old)
    }
    requires ready { IsReadyToWalk s.old.b.terms s.old.graph.records visit.«record» }
    ensures goes {
        GoesIf lender.new s.old s.new
          (λ _. IsReadyToWalk s.old.b.terms s.old.graph.records visit.«record»)
          λ _. ⊤
    }
    ensures more { length s.old.graph.records ≤ length s.new.graph.records }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
{
    let plan = s.graph.plan(visit.record);
    let is_done = visit.next_edge >= s.graph.edges.end_of(plan.edges);
    if is_done & visit.is_before_trial {
        return guards::try_visited(s, visit);
    } else if is_done {
        return complete(s, visit);
    }
    let (edge, own) = (s.graph.edge(visit.next_edge), s.graph.visits.len());
    let waits = visit.is_before_trial & !s.graph.plan(edge.target).takes_nothing;
    if waits | plan.drops(visit.next_edge) {
        let next_edge = visit.next_edge + 1;
        return put_visit(&mut s.graph, own, Visit { next_edge, ..visit });
    }

    put_visit(&mut s.graph, own, visit);
    if enter(s, lender, edge.target) {
        return;
    }
    let next = Visit {
        next_edge: visit.next_edge + 1,
        least: visit.least.min(s.graph.plan(edge.target).reaches),
        ..visit
    };
    put_visit(&mut s.graph, own, next);
}

/// Says whether it is a small function that is neither finished nor open.
#[never_panics]
fn enter<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    id: RecordId,
) -> bool
where
    l >= 1,
    logic l
    requires { (id < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    ensures goes { Goes lender.new s.old s.new λ _. ⊤ }
    ensures more { length s.old.graph.records ≤ length s.new.graph.records }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
{
    let plan = s.graph.plan(id);
    let is_settled = !plan.is_small | plan.is_breaker | (plan.reaches != NONE);
    if is_settled || s.graph.records.item(id).code != NONE {
        return false;
    }

    targets::choose_targets(s, lender, id);
    if !s.graph.records.item(id).is_usable {
        return false;
    }
    let (plan, position) = (s.graph.plan(id), open(&mut s.graph, id));
    let reaches = position;
    set_plan(&mut s.graph, id, Plan { reaches, ..plan });
    let visit = Visit {
        record: id,
        position,
        next_edge: plan.edges.start,
        least: NONE,
        is_before_trial: plan.awaits_trial(),
    };
    let count = s.graph.visits.len();
    put_visit(&mut s.graph, count, visit);
    true
}

#[never_panics]
fn open<level l>(g: &mut Graph<'_>, id: RecordId) -> u32
where
    l >= 1,
    logic l
    requires { id < length g.old.records }
    ensures adjusts { Adjusts g.old g.new }
    ensures same { (g.new.records ≡ g.old.records) × (g.new.edges ≡ g.old.edges) }
{
    g.open.push(id)
}

#[never_panics]
fn complete<level l>(s: &mut Specializer<'_>, visit: Visit)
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
    if cycles::waits(&s.graph, visit) {
        return cycles::put_off(&s.b.terms, &mut s.graph, visit);
    }
    let name = graph::name_of(&s.b.terms, &s.graph, visit.record);
    let Some(code) = finish(s, visit.record) else {
        let (plan, is_small) = (s.graph.plan(visit.record), false);
        set_plan(&mut s.graph, visit.record, Plan { is_small, ..plan });
        return close(&mut s.graph, visit, NEVER);
    };
    let cost = cost_of(&mut s.b, &s.graph, &code, visit.least != NONE);
    keep_finished(&mut s.graph, visit.record, code, name);
    close(&mut s.graph, visit, cost);
}

#[never_panics]
fn keep_finished<'a>(g: &mut Graph<'a>, id: RecordId, code: Code, name: &'a Name)
    requires { id < length g.old.records }
    ensures keeps { KeepsFinished g.old g.new id code }
    ensures count { length g.new.records ≡ length g.old.records }
{
    let code = g.codes.push(code);
    let record = g.records.item(id);
    g.records.put(id, Record { code, ..record });
    g.names.push(name);
}

#[never_panics]
fn close<level l>(g: &mut Graph<'_>, visit: Visit, cost: Cost)
where
    l >= 1,
    logic l
    requires { visit.«record» < length g.old.records }
    ensures adjusts { Adjusts g.old g.new }
    ensures records { g.new.records ≡ g.old.records }
{
    let (plan, reaches) = (g.plan(visit.record), visit.least);
    set_plan(
        g,
        visit.record,
        Plan {
            cost: cost.size,
            whole_cost: cost.whole_size,
            reaches,
            ..plan
        },
    );
    while visit.least >= visit.position
        && let Some(closed) = take_open(g, visit.position)
    {
        let (plan, reaches) = (g.plan(closed), NONE);
        set_plan(g, closed, Plan { reaches, ..plan });
    }
}

/// The last one, unless it comes before `position`.
#[never_panics]
fn take_open<level l>(g: &mut Graph<'_>, position: u32) -> Option<RecordId>
where
    l >= 1,
    logic l
    ensures adjusts { Adjusts g.old g.new }
    ensures records { g.new.records ≡ g.old.records }
    ensures is_record { IfSome result λ it. it < length g.new.records }
{
    if g.open.len() <= position {
        return None;
    }
    g.open.pop()
}

#[never_panics]
fn finish<level l>(s: &mut Specializer<'_>, id: RecordId) -> Option<Code>
where
    l >= 1,
    logic l
    requires held {
        (id < length s.old.graph.records) × IsHeld (core_of s.old) × LastsWhole (core_of s.old)
    }
    requires ready { IsReadyToWalk s.old.b.terms s.old.graph.records id }
    ensures lasting { s.new.lasting ≡ s.old.lasting }
    ensures records { s.new.graph.records ≡ s.old.graph.records }
    ensures others {
        (s.new.graph.templates ≡ s.old.graph.templates)
        × ((core_of s.new).read ≡ (core_of s.old).read)
        × (s.new.graph.queue ≡ s.old.graph.queue)
    }
    ensures code {
        Finishes (λ _. LastsWhole (core_of s.old)) (core_of s.old) (core_of s.new) id result
    }
{
    let finished = s.graph.records.item(id).code;
    if finished != NONE {
        return Some(s.graph.codes.item(finished));
    }
    let template = graph::template_of(&s.b.terms, &s.graph, id);
    let source = s.graph.codes.item(template.code);
    s.walker.cycle = s.graph.plan(id).cycle;
    s.walker.is_below = template.is_below;
    s.walker.sleeps = source.sleeps;
    s.walker.asks = source.asks;
    s.walker.helps = s.graph.policy.helps(&source);
    let environment = recall_values(&s.b, &s.graph, &mut s.walker.known, id, &source);
    let has_other_targets = targets::link_targets(&mut s.graph, id);
    if !is_walked(&s.b, &s.graph, &s.walker, id, &source, environment) & !has_other_targets {
        return Some(source);
    }
    let walked = walk::specialize(
        &mut s.b,
        &s.graph,
        &mut s.walker,
        &mut s.marks,
        &source,
        environment,
    );
    if let Some(code) = walked {
        return Some(code);
    }
    // A copy's name says which targets it calls.
    if environment.is_some() | has_other_targets {
        return None;
    }
    Some(source)
}

#[never_panics]
fn is_walked(
    b: &Builder<'_>,
    g: &Graph<'_>,
    w: &Walker,
    id: RecordId,
    source: &Code,
    environment: Option<Environment>,
) -> bool
    requires { (id < length g.now.records) × IsIndexed b.now.terms g.now }
    ensures { result ≡ false → environment ≡ None }
{
    environment.is_some()
        || source.has_loop
        || joins_to_return(b, source)
        || has_inlined_callee(&b.terms, g, w, id)
}

/// A walk returns from each way at once, so a value is built where it goes. Branches that only pick a
/// number or a tag do better as they are.
#[never_panics]
fn joins_to_return(b: &Builder<'_>, source: &Code) -> bool {
    let (start, len) = (
        source.instructions.start as usize,
        source.instructions.len as usize,
    );
    let Some(rows) = b.store.instructions.as_slice().get(start..start + len) else {
        return false;
    };
    let has_parts = |it: &Instruction| match it.op {
        Op::Construct => it.b > 0,
        Op::Load | Op::Call | Op::Extract => true,
        _ => false,
    };
    source.result >= SCALAR_COUNT
        && ends_at_join(rows)
        && rows
            .iter()
            .any(|it| it.ty == source.result && has_parts(it))
}

/// The values that were found when the function was explored.
#[never_panics]
fn recall_values<level l>(
    b: &Builder<'_>,
    g: &Graph<'_>,
    known: &mut Table<TermId>,
    id: RecordId,
    source: &Code,
) -> Option<Environment>
where
    l >= 1,
    logic l
    requires { IsSetToRecall b.now g.now id source.now }
    ensures { RecallsValues b.now g.now known.new id source.now result }
{
    let record = g.records.item(id);
    if b.terms.look(record.instance).arguments.len == 0 {
        return None;
    }

    let (lists, values) = (&b.store.lists, record.values);
    recall_all(known, lists, source.terms, &g.evaluated, values);
    Some(evaluate::environment(record.instance))
}

#[never_panics]
fn recall_all(
    known: &mut Table<TermId>,
    lists: &Table<u32>,
    listed: Span,
    evaluated: &Table<TermId>,
    values: Span,
)
    requires { AreRecorded lists.now listed evaluated.now values }
    ensures { AreKnown lists.now listed evaluated.now values known.new listed.len }
{
    for index in 0..listed.len {
        let (open, value) = (
            lists.item(listed.at(index)),
            evaluated.item(values.at(index)),
        );
        known.grow(open + 1, NONE);
        known.put(open, value);
    }
}

#[never_panics]
fn has_inlined_callee(terms: &Terms<'_>, g: &Graph<'_>, w: &Walker, id: RecordId) -> bool
    requires { (id < length g.now.records) × IsIndexed terms.now g.now }
{
    let edges = g.plan(id).edges;
    for index in edges.start..g.edges.end_of(edges) {
        let edge = g.edge(index);
        if inlinable(terms, g, w, edge.target, false, w.loops > 0).is_some() {
            return true;
        }
    }
    false
}

#[inline]
#[never_panics]
pub(crate) fn to_inline<level l>(
    terms: &Terms<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    callee: TermId,
    is_own_call: bool,
    is_decided: bool,
    is_in_loop: bool,
) -> Option<Code>
where
    l >= 1,
    logic l
    requires { IsIndexed terms.now g.now × HasRecord terms.now callee }
    ensures code { IfSome result (CanInline terms.now g.now callee) }
    ensures found { IfSome result (IsFinishedCode terms.now g.now callee) }
    ensures walker { Inlines w.old w.new result }
{
    let id = terms.known(callee).memo;
    if w.is_trial && !guards::is_sure_guard(g, id) {
        return None;
    }
    let code = inlinable(terms, g, w, id, is_decided, is_in_loop)?;
    let least = if is_own_call { ROOM_PER_CALL } else { 0 };
    w.room = room_left(g, w.room.max(least), id, is_decided)?;
    w.sleeps |= code.sleeps;
    w.asks |= code.asks;
    Some(code)
}
