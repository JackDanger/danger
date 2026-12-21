// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Optimizes one node of the plan, and checks the result against the limits.

ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use HasItsTerms };
ghost {
  from Rattle.mir_optimizer.specs.Waves.Jobs use
    HasJobs, HasReader, Improves, IsDone, IsJob, IsListed, NameInstances, NamesInstance,
    RunsAsSource, StandsFor, Works, World, callee_for
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use IsWalkable };
ghost { from Rattle.mir_optimizer.specs.Terms use AreCallsBelow, IsInstance, KeepsItems, count_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleLemmas.Tests use IsTrue };

use super::jobs::{Job, Jobs};
use super::measure::{Measured, measure};
use crate::advice::Earlier;
use crate::checks;
use crate::checks::Mention;
use crate::finished::{Finished, Summary};
use crate::heuristics::{Advisor, NodeId, Plan, has_rare_vectors};
use crate::passes::pick::has_pick_left;
use crate::passes::resolve::resolve;
use crate::scope::{can_enter, is_plain};
use crate::table::Table;
use crate::terms::{TermId, Terms, is_same_term};
use crate::typing::has_its_terms;
use crate::worker::{Optimized, Worker};
use base::{ItemId, Name};
use limits::MAX_LOCALS_GROWTH;
use mir::{Function, FunctionRef, PackedFunction};
use mir_library::{Reader, as_reader};
use rewrite::Missed;

const DEVIRTUALIZING_ROUNDS: u32 = 3;

/// What a function that doesn't recurse may add to the limit on its frame.
const SPARE_FRAME_BYTES: u64 = 16_384;

/// What one that does may add for a callee whose frame the recursion holds anyway.
const BYTES_PER_STATEMENT: u64 = 16;

/// A local below this holds a few words, such as where a panic happened.
const LARGE_LOCAL_BYTES: u64 = 33;

/// Variables up to this size leave ample room in O3's tables.
const MOST_GROWN_BYTES: u64 = 1 << 23;

#[derive(Drop)]
pub struct Done {
    pub node: NodeId,
    pub id: ItemId,
    pub name: Name,
    pub source: Finished,
    /// The functions that have to exist for it.
    pub named: Vec<ItemId>,
    /// All that it calls or points to, last first.
    pub leads_to: Vec<u64>,
    /// Those that it calls in loops.
    pub looped: Vec<u64>,
}

/// One try at a node.
#[derive(Clone, Copy)]
struct Attempt {
    node: NodeId,
    job: Job,
    /// The job's instance, in the worker's terms. A result that is optimized again is its own.
    instance: TermId,
    inlining: Inlining,
    splits_large: bool,
    picks: bool,
}

#[derive(Clone, Copy)]
enum Inlining {
    Freely,
    /// Only where that costs no fuel.
    Sparingly,
    Not,
    /// For a function that has been optimized.
    InLoops,
}

/// A function that breaks a limit is tried again with less inlining, and then with less splitting.
/// `spare` is for weighing it.
/// It refuses a function that the passes can't start from, and skips a coroutine with no plain form.
pub fn optimize_node(
    worker: &mut Worker<'_>,
    spare: &mut Terms<'_>,
    earlier: &Earlier<'_, '_>,
    node: NodeId,
) -> Result<Done, Missed>
    requires { node < length earlier.now.jobs.now.jobs }
    ensures listed { IfOk result (IsListed earlier.now.jobs.now) }
    ensures done {
        Works earlier.now worker.old.draft.terms worker.new.draft.terms
          λ w _. IfOk result (IsDone w earlier.now.jobs.now)
    }
    ensures items { KeepsItems worker.old.draft.terms worker.new.draft.terms }
{
    let Some(job) = earlier.jobs.job(node) else {
        return Err(Missed::NoBody);
    };
    let instance = import(&mut worker.draft.terms, earlier, node, job)?;
    let first = Attempt {
        node,
        job,
        instance,
        inlining: Inlining::Freely,
        splits_large: true,
        picks: true,
    };
    if let Some(reader) = as_reader(&earlier.jobs.source(job).item().get()) {
        return read_constant(worker, spare, earlier, first, reader);
    }
    let written = earlier.jobs.source(job).item();
    match resume::as_plain(&written.get()) {
        Some(plain) => attempt_in_turn(worker, spare, earlier, &plain, first),
        None if is_plain(&written.get()) => attempt_in_turn(worker, spare, earlier, written, first),
        None => Err(Missed::Coroutine),
    }
}

/// Inlines calls in loops into the node's result, now that all are optimized. `None` if it stays.
pub fn optimize_again(
    worker: &mut Worker<'_>,
    spare: &mut Terms<'_>,
    earlier: &Earlier<'_, '_>,
    node: NodeId,
) -> Option<Done>
    requires { node < length earlier.now.jobs.now.jobs }
    ensures listed { IfSome result (IsListed earlier.now.jobs.now) }
    ensures done {
        Works earlier.now worker.old.draft.terms worker.new.draft.terms
          λ w _. IfSome result (IsDone w earlier.now.jobs.now)
    }
    ensures items { KeepsItems worker.old.draft.terms worker.new.draft.terms }
{
    let job = earlier.jobs.job(node)?;
    let old = &earlier.result_of(node)?.function;
    let it = Attempt {
        node,
        job,
        instance: worker.draft.terms.function(job.id),
        inlining: Inlining::InLoops,
        splits_large: true,
        picks: false,
    };
    if !worker.has_offers(&old.get(), &mut advisor_for(earlier, it)) {
        return None;
    }
    let Ok(function) = run_passes(worker, old, it.instance, earlier, it) else {
        return None;
    };
    match check_limits(function, spare, earlier, old, it) {
        Ok(done) => Some(done),
        Err(_) => None,
    }
}

/// `start` is the job's source, or the plain form of a coroutine.
fn attempt_in_turn(
    worker: &mut Worker<'_>,
    spare: &mut Terms<'_>,
    earlier: &Earlier<'_, '_>,
    start: &PackedFunction,
    first: Attempt,
) -> Result<Done, Missed>
    requires job { IsJob earlier.now.jobs.now first.node first.job }
    requires instance { first.instance < count_of worker.old.draft.terms }
    requires start { RunsAsSource earlier.now.jobs.now first.job start.now }
    ensures listed { IfOk result (IsListed earlier.now.jobs.now) }
    ensures done {
        Works earlier.now worker.old.draft.terms worker.new.draft.terms λ w c.
          IsInstance c first.instance (callee_for w first.job.id)
          → IfOk result (IsDone w earlier.now.jobs.now)
    }
    ensures items { KeepsItems worker.old.draft.terms worker.new.draft.terms }
{
    if !can_enter(&start.get()) {
        worker.draft.terms.refuse();
        return Err(Missed::Refused);
    }
    // Inlining adds its callees' locals, and splitting a copy for each use of a whole value.
    let (rounds, splitting) = tries(earlier.jobs.plan, first.node);
    let mut missed = Missed::Refused;
    for round in 0..rounds {
        let it = Attempt {
            inlining: match round % 3 {
                0 => Inlining::Freely,
                1 => Inlining::Sparingly,
                _ => Inlining::Not,
            },
            splits_large: round < splitting,
            ..first
        };
        match attempt(worker, spare, earlier, start, it) {
            Ok(done) => return Ok(done),
            Err(why) => missed = why,
        }
    }
    Err(missed)
}

/// How many there are, and how many of them may add locals freely. Those of a large function are slow.
fn tries(plan: &Plan<'_>, node: NodeId) -> (u32, u32)
    requires { node < length plan.now.choices }
{
    if plan.is_large(node) { (3, 1) } else { (6, 3) }
}

/// The passes start from the body that the reader has at this instance's impl.
fn read_constant(
    worker: &mut Worker<'_>,
    spare: &mut Terms<'_>,
    earlier: &Earlier<'_, '_>,
    it: Attempt,
    reader: Reader,
) -> Result<Done, Missed>
    requires job { IsJob earlier.now.jobs.now it.node it.job }
    requires instance { it.instance < count_of worker.old.draft.terms }
    requires reader { HasReader earlier.now.jobs.now it.job reader }
    ensures listed { IfOk result (IsListed earlier.now.jobs.now) }
    ensures done {
        Works earlier.now worker.old.draft.terms worker.new.draft.terms λ w c.
          IsInstance c it.instance (callee_for w it.job.id)
          → IfOk result (IsDone w earlier.now.jobs.now)
    }
    ensures items { KeepsItems worker.old.draft.terms worker.new.draft.terms }
{
    hooks::optimizing();
    let jobs = earlier.jobs;
    let written = jobs.source(it.job).item().get();
    let terms = &mut worker.draft.terms;
    let Some(start) = resolve(&written, reader, it.instance, &jobs.statics, terms) else {
        return Err(Missed::UnknownConstant);
    };
    if !can_enter(&start.get()) {
        worker.draft.terms.refuse();
        return Err(Missed::Refused);
    }
    let function = run_passes(worker, &start, it.instance, earlier, it)?;
    check_limits(function, spare, earlier, &start, it)
}

fn import(
    terms: &mut Terms<'_>,
    earlier: &Earlier<'_, '_>,
    node: NodeId,
    job: Job,
) -> Result<TermId, Missed>
    requires { IsJob earlier.now.jobs.now node job }
    ensures learns {
        Works earlier.now terms.old terms.new
          λ w c. IfOk result λ term. IsInstance c term (callee_for w job.id)
    }
    ensures items { KeepsItems terms.old terms.new }
    ensures has { IfOk result λ term. term < count_of terms.new }
{
    let instance = terms.import(earlier.jobs.terms, job.instance);
    if is_same_term(terms, instance, earlier.jobs.terms, job.instance) {
        Ok(instance)
    } else {
        Err(Missed::SameHash)
    }
}

fn attempt(
    worker: &mut Worker<'_>,
    spare: &mut Terms<'_>,
    earlier: &Earlier<'_, '_>,
    start: &PackedFunction,
    it: Attempt,
) -> Result<Done, Missed>
    requires job { IsJob earlier.now.jobs.now it.node it.job }
    requires instance { it.instance < count_of worker.old.draft.terms }
    requires start { RunsAsSource earlier.now.jobs.now it.job start.now × IsWalkable start.now }
    ensures listed { IfOk result (IsListed earlier.now.jobs.now) }
    ensures done {
        Works earlier.now worker.old.draft.terms worker.new.draft.terms λ w c.
          IsInstance c it.instance (callee_for w it.job.id)
          → IfOk result (IsDone w earlier.now.jobs.now)
    }
    ensures items { KeepsItems worker.old.draft.terms worker.new.draft.terms }
{
    let function = improve_picking(worker, earlier, start, it)?;
    check_limits(function, spare, earlier, start, it)
}

/// A switch in place of a load pays only if its loop is then written out.
fn improve_picking(
    worker: &mut Worker<'_>,
    earlier: &Earlier<'_, '_>,
    start: &PackedFunction,
    it: Attempt,
) -> Result<PackedFunction, Missed>
    requires job { IsJob earlier.now.jobs.now it.node it.job }
    requires instance { it.instance < count_of worker.old.draft.terms }
    requires start { RunsAsSource earlier.now.jobs.now it.job start.now × IsWalkable start.now }
    ensures walkable { IfOk result IsWalkable }
    ensures learns {
        Works earlier.now worker.old.draft.terms worker.new.draft.terms λ w c.
          IsInstance c it.instance (callee_for w it.job.id) → IfOk result (StandsFor w it.job.id)
    }
    ensures items { KeepsItems worker.old.draft.terms worker.new.draft.terms }
{
    worker.has_picked = false;
    let function = improve(worker, earlier, start, it)?;
    if !worker.has_picked || !has_pick_left(&function.get()) {
        return Ok(function);
    }
    improve(worker, earlier, start, Attempt { picks: false, ..it })
}

fn improve(
    worker: &mut Worker<'_>,
    earlier: &Earlier<'_, '_>,
    start: &PackedFunction,
    it: Attempt,
) -> Result<PackedFunction, Missed>
    requires job { IsJob earlier.now.jobs.now it.node it.job }
    requires instance { it.instance < count_of worker.old.draft.terms }
    requires start { RunsAsSource earlier.now.jobs.now it.job start.now × IsWalkable start.now }
    ensures walkable { IfOk result IsWalkable }
    ensures learns {
        Works earlier.now worker.old.draft.terms worker.new.draft.terms λ w c.
          IsInstance c it.instance (callee_for w it.job.id) → IfOk result (StandsFor w it.job.id)
    }
    ensures items { KeepsItems worker.old.draft.terms worker.new.draft.terms }
{
    hooks::optimizing();
    let (job, instance) = (it.job, it.instance);
    let mut function = run_passes(worker, start, instance, earlier, it)?;

    // Each round may inline a method that makes another call through a table.
    for _round in 0..DEVIRTUALIZING_ROUNDS {
        if !worker.has_new_calls {
            return Ok(function);
        }
        function = improve_again(worker, &function, job.id, earlier, it)?;
    }
    Ok(function)
}

fn improve_again(
    worker: &mut Worker<'_>,
    function: &PackedFunction,
    id: ItemId,
    earlier: &Earlier<'_, '_>,
    it: Attempt,
) -> Result<PackedFunction, Missed>
    requires job { IsJob earlier.now.jobs.now it.node it.job }
    requires function { IsWalkable function.now }
    ensures walkable { IfOk result IsWalkable }
    ensures learns {
        Works earlier.now worker.old.draft.terms worker.new.draft.terms
          λ w _. StandsFor w id function.now → IfOk result (StandsFor w id)
    }
    ensures items { KeepsItems worker.old.draft.terms worker.new.draft.terms }
{
    let itself = worker.draft.terms.function(id);
    run_passes(worker, function, itself, earlier, it)
}

fn run_passes(
    worker: &mut Worker<'_>,
    function: &PackedFunction,
    instance: TermId,
    earlier: &Earlier<'_, '_>,
    it: Attempt,
) -> Result<PackedFunction, Missed>
    requires job { IsJob earlier.now.jobs.now it.node it.job }
    requires instance { instance < count_of worker.old.draft.terms }
    requires function { IsWalkable function.now }
    ensures walkable { IfOk result IsWalkable }
    ensures learns {
        Works earlier.now worker.old.draft.terms worker.new.draft.terms
          λ w c. IfOk result (Improves w c instance function.now)
    }
    ensures items { KeepsItems worker.old.draft.terms worker.new.draft.terms }
{
    let mut advisor = advisor_for(earlier, it);
    advisor.allow_large_splits(it.splits_large);
    advisor.allow_picks(it.picks);
    let Some(optimized) = worker.optimize(&function.get(), instance, &mut advisor, earlier) else {
        return Err(Missed::LargeType);
    };
    let Optimized { function, calls } = optimized;
    check_calls(&calls, &worker.draft.terms, earlier.jobs)?;
    Ok(function)
}

fn advisor_for<'p, 'l>(earlier: &Earlier<'p, 'l>, it: Attempt) -> Advisor<'p, 'l>
    requires { IsJob earlier.now.jobs.now it.node it.job }
{
    let (plan, finished) = (earlier.jobs.plan, earlier.finished);
    match it.inlining {
        Inlining::Freely => Advisor::new(plan, finished, it.node),
        Inlining::Sparingly => Advisor::without_fuel(plan, finished, it.node),
        Inlining::Not => Advisor::without_inlining(plan, finished, it.node),
        Inlining::InLoops => Advisor::again(plan, finished, it.node, earlier.callers),
    }
}

/// An instance's id is a hash, so this compares the terms.
fn check_calls(
    calls: &Table<(ItemId, TermId)>,
    terms: &Terms<'_>,
    jobs: &Jobs<'_, '_>,
) -> Result<(), Missed>
    requires { AreCallsBelow (count_of terms.now) calls.now }
    ensures { IfOk result λ _. NameInstances jobs.now terms.now calls.now (length calls.now) }
{
    for index in 0..calls.len() {
        let (id, term) = calls.item(index);
        check_call(id, term, terms, jobs)?;
    }
    Ok(())
}

fn check_call(
    id: ItemId,
    term: TermId,
    terms: &Terms<'_>,
    jobs: &Jobs<'_, '_>,
) -> Result<(), Missed>
    requires { term < count_of terms.now }
    ensures { IfOk result λ _. NamesInstance jobs.now terms.now (id, term) }
{
    let Some((_, job)) = jobs.find(id) else {
        return Err(Missed::SameHash);
    };
    let is_same = is_same_term(terms, term, jobs.terms, job.instance);
    if job.is_instance & is_same {
        Ok(())
    } else {
        Err(Missed::SameHash)
    }
}

fn check_limits(
    function: PackedFunction,
    spare: &mut Terms<'_>,
    earlier: &Earlier<'_, '_>,
    start: &PackedFunction,
    it: Attempt,
) -> Result<Done, Missed>
    requires job { IsJob earlier.now.jobs.now it.node it.job }
    requires start { HasItsTerms start.now }
    requires walkable { IsWalkable function }
    ensures listed { IfOk result (IsListed earlier.now.jobs.now) }
    ensures done {
        (w : World)
        → HasJobs w earlier.now.jobs.now
        → StandsFor w it.job.id function
        → IfOk result (IsDone w earlier.now.jobs.now)
    }
{
    let jobs = earlier.jobs;
    let written = function.get();
    if outgrows(&written, jobs, start, it, spare) {
        return Err(Missed::LocalsGrew);
    }

    let Some(measured) = measure(&written, it.job.id, spare) else {
        return Err(Missed::LargeType);
    };
    let Some(named) = checks::named_functions(&written, &measured.mentions, jobs.declarations)
    else {
        return Err(Missed::Undeclared);
    };
    if !seems_to_fit(measured.frame_bytes, jobs, start, it, spare) {
        return Err(Missed::FrameGrew);
    }
    let last_size = weight(&written, &measured, it);
    let is_awaited = jobs.plan.may_be_inlined(it.node);
    let summary = Summary {
        storage_bytes: measured.storage_bytes,
        buffer_bytes: measured.buffer_bytes,
        hint: jobs.plan.node(it.node).hint,
        size: if is_awaited { last_size } else { None },
        last_size,
        cost: measured.cost,
        loop_depth: measured.loop_depth,
    };
    let leads_to = ids_last_first(&measured.mentions);
    let looped = measured.looped.clone();
    drop(measured);
    drop(written);
    Ok(done(
        jobs,
        it,
        Finished { function, summary },
        named,
        leads_to,
        looped,
    ))
}

/// One that calls itself isn't inlined, since the call would stay.
fn weight(function: &Function<'_>, measured: &Measured<'_>, it: Attempt) -> Option<u32> {
    if has_rare_vectors(function) || calls(&measured.mentions, it.job.id) {
        return None;
    }
    // Statements that cost nothing still take time to compile.
    let price = measured.cost.max(measured.size? / 8);
    price.checked_add(measured.frame_weight?)
}

fn calls(mentions: &[Mention<'_>], id: ItemId) -> bool {
    for mention in mentions {
        if matches!(mention, Mention::Call(FunctionRef::Function(callee, _)) if *callee == id) {
            return true;
        }
    }
    false
}

fn ids_last_first(mentions: &[Mention<'_>]) -> Vec<u64> {
    let mut ids = Vec::new();
    for mention in mentions {
        if let Mention::Call(FunctionRef::Function(id, _))
        | Mention::Pointer(FunctionRef::Function(id, _)) = mention
        {
            ids.push(id.to_bits());
        }
    }
    ids.reverse();
    ids
}

fn seems_to_fit(
    bytes: u64,
    jobs: &Jobs<'_, '_>,
    start: &PackedFunction,
    it: Attempt,
    spare: &mut Terms<'_>,
) -> bool
    requires job { IsJob jobs.now it.node it.job }
    requires start { HasItsTerms start.now }
{
    let more = spare_bytes(jobs.plan, it.node);
    bytes <= more || bytes <= limit_for(jobs, start, it.job, spare).saturating_add(more)
}

/// Whether it is large, and its variables came to take too much more room than the start's. Small
/// ones may take four times that, since each inlined check brings a few, while they are few enough.
fn outgrows(
    function: &Function<'_>,
    jobs: &Jobs<'_, '_>,
    start: &PackedFunction,
    it: Attempt,
    spare: &mut Terms<'_>,
) -> bool
    requires job { IsJob jobs.now it.node it.job }
    requires start { HasItsTerms start.now }
    requires typed { HasItsTerms function.now }
{
    if !jobs.plan.is_large(it.node) {
        return false;
    }
    let instance = spare.import(jobs.terms, it.job.instance);
    let old = checks::variables_bytes(&start.get(), 0, instance, spare);
    let itself = spare.function(it.job.id);
    let new = checks::variables_bytes(function, 0, itself, spare);
    let again = spare.function(it.job.id);
    let large = checks::variables_bytes(function, LARGE_LOCAL_BYTES, again, spare);
    let most = old.saturating_mul(MAX_LOCALS_GROWTH);
    let more = spare_bytes(jobs.plan, it.node);
    let is_safe = new <= MOST_GROWN_BYTES && !jobs.plan.has_outgrown(it.node);
    let times = if is_safe { 4 } else { 1 };
    large > most.saturating_add(more) || new > most.saturating_mul(times).saturating_add(more)
}

fn spare_bytes(plan: &Plan<'_>, node: NodeId) -> u64
    requires { node < length plan.now.choices }
{
    if plan.may_recurse(node) {
        plan.statements_on_cycle(node)
            .saturating_mul(BYTES_PER_STATEMENT)
            .min(SPARE_FRAME_BYTES)
    } else {
        SPARE_FRAME_BYTES
    }
}

/// Nothing fits the frame of a function that lacks a term which it names.
fn limit_for(jobs: &Jobs<'_, '_>, start: &PackedFunction, job: Job, spare: &mut Terms<'_>) -> u64
    requires job { (node : _) × IsJob jobs.now node job }
    requires start { HasItsTerms start.now }
{
    let original = jobs.original(job).item();
    let instance = spare.import(jobs.terms, job.instance);
    if is_typed(original, start) {
        checks::frame_limit(&original.get(), instance, spare)
    } else {
        0
    }
}

/// The original is mostly what the passes started from, which has been tested.
fn is_typed(original: &PackedFunction, source: &PackedFunction) -> bool
    requires { HasItsTerms source.now }
    ensures { IsTrue result → HasItsTerms original.now }
{
    original.is_same(source) || has_its_terms(&original.get())
}

fn done(
    jobs: &Jobs<'_, '_>,
    it: Attempt,
    source: Finished,
    named: Vec<ItemId>,
    leads_to: Vec<u64>,
    looped: Vec<u64>,
) -> Done
    requires { IsJob jobs.now it.node it.job }
    ensures {
        result ≡ record result { node = it.node; id = it.job.id; source = source; named = named }
    }
{
    let name = jobs.name(it.node, it.job);
    hooks::optimized(&it.job.id, &name, &source.function);
    Done {
        node: it.node,
        id: it.job.id,
        name,
        source,
        named,
        leads_to,
        looped,
    }
}
