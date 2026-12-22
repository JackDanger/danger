// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Optimizes a crate's functions in parallel. Each sees the results of the plan's earlier waves, and
//! waits only for those that it asks for.

ghost { from Rattle.mir_optimizer.specs.Waves.Calls use AreBelow };
ghost {
  from Rattle.mir_optimizer.specs.Waves.Jobs use AreDone, AreSettled, IsDone, IsListed, Sees, Works
};
ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost { from Rattle.mir_optimizer.specs.Terms use KeepsItems, SameItems };
ghost { from Rattle.rewrite.specs.Internal.Rewrite use IsRewrite };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfErr, IfOk };

mod cells;
mod jobs;
mod left;
mod measure;
mod node;
mod order;
mod output;
mod view;

use crate::advice::Earlier;
use crate::heuristics::{Budget, NodeId, Outgrown, Plan};
use crate::terms::Terms;
use crate::worker::Worker;
use base::ItemId;
use cells::Cells;
pub use jobs::Jobs;
use limits::MAX_WAVE_BATCHES;
use mir_library::{Bodies, Declarations, Lent};
use left::calls_left;
use node::{Done, optimize_again, optimize_node};
use output::Refusal;
use pool::Pool;
use profile::Profile;
use rewrite::{Missed, Rewrite};
use std::collections::HashSet;
use std::mem::take;
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering::Relaxed;
use std::sync::{Arc, Mutex};
use view::View;

/// The nodes that have no result, with their functions and the reasons.
type Misses = Vec<(NodeId, ItemId, Missed)>;

/// Changes the crate's own functions, and adds instances. The limit on a frame comes from `originals`.
pub fn rewrite<'l>(
    crate_id: ItemId,
    own: &Bodies,
    library: Lent<'l>,
    originals: Lent<'_>,
    budget: Budget,
    pool: &Pool,
) -> Rewrite
    ensures { IsRewrite result }
{
    let (profile, outgrown) = (Profile::none(), Outgrown::none());
    rewrite_by(
        crate_id, own, library, originals, budget, &profile, &outgrown, pool,
    )
}

/// The same, and it inlines the calls that were hot, and holds back what has grown too much.
pub fn rewrite_by<'l>(
    crate_id: ItemId,
    own: &Bodies,
    library: Lent<'l>,
    originals: Lent<'_>,
    budget: Budget,
    profile: &'l Profile,
    outgrown: &'l Outgrown,
    pool: &Pool,
) -> Rewrite
    ensures { IsRewrite result }
{
    let mut plan = Plan::new(
        crate_id,
        own.functions(),
        library,
        budget,
        profile,
        outgrown,
    );
    let mut missed = Vec::new();
    loop {
        let jobs = Jobs::new(&plan, originals);
        let (mut have_results, done, misses) = run(&jobs, pool);
        add_in_order(misses, &mut missed);
        match output::rewrite_from(jobs, done) {
            Ok(rewrite) => return rewrite.with_missed(missed),
            Err(Refusal::Node(node)) => have_results[node] = false,
        }
        plan.withdraw_failures(&have_results);
    }
}

/// In the order of the nodes, whichever thread had them.
fn add_in_order(mut misses: Misses, out: &mut Vec<(ItemId, Missed)>) {
    misses.sort_by_key(|it: &(NodeId, ItemId, Missed)| it.0);
    for (_, function, why) in misses {
        out.push((function, why));
    }
}

fn add_miss(jobs: &Jobs<'_, '_>, node: NodeId, why: Missed, misses: &mut Misses)
    requires { node < length jobs.now.jobs }
{
    misses.push((node, jobs.plan.node(node).function, why));
}

/// Which nodes have results, those that the crate keeps, and why the others have none.
fn run(jobs: &Jobs<'_, '_>, pool: &Pool) -> (Vec<bool>, Vec<Done>, Misses)
    ensures done { AreSettled jobs.now result.1 }
    ensures nodes { length result.0 ≡ length jobs.now.jobs }
{
    let (workers, cells) = (Workers::new(jobs.declarations), Cells::new(jobs));
    let queue = Queue::new(jobs);
    let first = run_turns(&queue, &cells, &workers, pool);
    let done = run_again(first, queue.waves.as_slice(), &cells, &workers, pool);
    let misses = take(&mut *workers.misses.lock());
    (cells.have_results(), done, misses)
}

/// Optimizes once more the functions that still call in loops. Each sees the first result of every
/// node.
fn run_again<'l>(
    first: Vec<Done>,
    waves: &[u32],
    cells: &Cells<'_, 'l>,
    workers: &Workers<'l>,
    pool: &Pool,
) -> Vec<Done>
    requires items { workers.now.declarations.now.items ≡ cells.now.jobs.now.terms.now.0 }
    requires first { AreSettled cells.now.jobs.now first }
    ensures { AreSettled cells.now.jobs.now result }
{
    let (jobs, mut view) = (cells.jobs, View::new(cells));
    view.see_each(cells, waves);
    let left = calls_left(jobs, &first, view.finished.as_slice());
    let earlier = &Earlier {
        jobs,
        finished: view.finished.as_slice(),
        callers: left.callers.as_slice(),
    };
    let sight = &Sight {
        view: &view,
        waves,
        wave: u32::MAX,
    };
    let results = pool.map(
        &batches(left.callers_in_loops.as_slice()),
        move |nodes: &Vec<NodeId>| -> Vec<Done>
            requires items { workers.now.declarations.now.items ≡ jobs.now.terms.now.0 }
            requires jobs { earlier.now.jobs.now ≡ jobs.now }
            requires sees { Sees jobs.now earlier.now.finished.now }
            ensures { AreSettled jobs.now result }
        {
            let nodes = in_range(jobs, nodes);
            workers.optimize(earlier, nodes.as_slice(), sight, &mut Again::new())
        },
    );
    replace(jobs, first, join(jobs, results))
}

/// Adds those of `first` whose nodes have no newer result.
fn replace(jobs: &Jobs<'_, '_>, mut first: Vec<Done>, mut newer: Vec<Done>) -> Vec<Done>
    requires first { AreSettled jobs.now first }
    requires newer { AreSettled jobs.now newer }
    ensures { AreSettled jobs.now result }
{
    let mut replaced = HashSet::new();
    for it in newer.as_slice() {
        replaced.insert(it.node);
    }
    while let Some(it) = first.pop() {
        if !replaced.contains(&it.node) {
            newer.push(it);
        }
    }
    newer
}

fn join(jobs: &Jobs<'_, '_>, mut results: Vec<Vec<Done>>) -> Vec<Done>
    requires { Every (AreSettled jobs.now) results }
    ensures { AreSettled jobs.now result }
{
    let mut done = Vec::new();
    while let Some(mut more) = results.pop() {
        done.append(&mut more);
    }
    done
}

/// The batches go out in the order of their waves, so a thread only waits for those in work.
#[derive(Drop)]
struct Queue {
    batches: Vec<(u32, Vec<NodeId>)>,
    next: AtomicUsize,
    /// Each node's wave.
    waves: Vec<u32>,
}

impl Queue {
    fn new(jobs: &Jobs<'_, '_>) -> Self {
        let (mut all, mut wave) = (Vec::new(), 0u32);
        'waves: for nodes in jobs.plan.by_wave() {
            'batches: for batch in batches(&nodes) {
                all.push((wave, batch));
            }
            wave = wave.saturating_add(1);
        }
        Queue {
            batches: all,
            next: AtomicUsize::new(0),
            waves: jobs.plan.waves(),
        }
    }

    fn claim(&self) -> Option<&(u32, Vec<NodeId>)> {
        self.batches.get(self.next.fetch_add(1, Relaxed))
    }
}

/// Neighbors in a wave are often alike in size, so they are dealt out in turn.
fn batches(nodes: &[NodeId]) -> Vec<Vec<NodeId>> {
    let mut batches = Vec::new();
    for first in 0..nodes.len().min(MAX_WAVE_BATCHES) {
        batches.push(batch_from(nodes, first));
    }
    batches
}

fn batch_from(nodes: &[NodeId], first: usize) -> Vec<NodeId> {
    let (mut batch, mut index) = (Vec::new(), first);
    while index < nodes.len() {
        batch.push(nodes[index]);
        index = index.saturating_add(MAX_WAVE_BATCHES);
    }
    batch
}

fn run_turns<'l>(
    queue: &Queue,
    cells: &Cells<'_, 'l>,
    workers: &Workers<'l>,
    pool: &Pool,
) -> Vec<Done>
    requires { workers.now.declarations.now.items ≡ cells.now.jobs.now.terms.now.0 }
    ensures { AreSettled cells.now.jobs.now result }
{
    let turns = vec![(); pool.threads().min(queue.batches.len())];
    let results = pool.map(
        &turns,
        move |_turn: &()| -> Vec<Done>
            requires { workers.now.declarations.now.items ≡ cells.now.jobs.now.terms.now.0 }
            ensures { AreSettled cells.now.jobs.now result }
        { take_turn(queue, cells, workers) },
    );
    join(cells.jobs, results)
}

fn take_turn<'l>(queue: &Queue, cells: &Cells<'_, 'l>, workers: &Workers<'l>) -> Vec<Done>
    requires { workers.now.declarations.now.items ≡ cells.now.jobs.now.terms.now.0 }
    ensures { AreSettled cells.now.jobs.now result }
{
    let (mut view, mut done, mut unread) = (View::new(cells), Vec::new(), 0);
    while let Some((wave, nodes)) = queue.claim() {
        // A call through a pointer may turn out to lead to any of them.
        view.ended = cells.ended(queue.batches.as_slice(), &mut unread, *wave);
        run_batch(queue, *wave, nodes, cells, workers, &mut view, &mut done);
    }
    done
}

/// A node that asked for a result that it didn't see is optimized again.
fn run_batch<'c, 'l>(
    queue: &Queue,
    wave: u32,
    nodes: &[NodeId],
    cells: &'c Cells<'_, 'l>,
    workers: &Workers<'l>,
    view: &mut View<'c>,
    done: &mut Vec<Done>,
)
    requires items { workers.now.declarations.now.items ≡ cells.now.jobs.now.terms.now.0 }
    requires sees { Sees cells.now.jobs.now view.old.finished }
    requires so_far { AreSettled cells.now.jobs.now done.old }
    ensures sees { Sees cells.now.jobs.now view.new.finished }
    ensures done { AreSettled cells.now.jobs.now done.new }
{
    let (jobs, waves) = (cells.jobs, queue.waves.as_slice());
    let mut left = in_range(jobs, nodes);
    let mut wanted = jobs.plan.callees_of(left.as_slice());
    while left.len() > 0 {
        view.see_all(cells, wanted.as_slice(), waves, wave);
        let earlier = Earlier {
            jobs,
            finished: view.finished.as_slice(),
            callers: &[],
        };
        let sight = Sight { view, waves, wave };
        let mut again = Again::new();
        let results = workers.optimize(&earlier, left.as_slice(), &sight, &mut again);
        keep(cells, done, results);
        let Again { nodes, lacking, .. } = again;
        (left, wanted) = (in_range(jobs, nodes.as_slice()), lacking);
    }
    for node in nodes {
        cells.close(*node);
    }
}

fn in_range(jobs: &Jobs<'_, '_>, nodes: &[NodeId]) -> Vec<NodeId>
    ensures { AreBelow (length jobs.now.jobs) result }
{
    let mut inside = Vec::with_capacity(nodes.len());
    for node in nodes {
        if (*node as usize) < jobs.jobs.len() {
            inside.push(*node);
        }
    }
    inside
}

#[derive(Drop)]
struct Sight<'s, 'c> {
    view: &'s View<'c>,
    waves: &'s [u32],
    wave: u32,
}

/// The nodes to optimize again, and the results that they lacked.
#[derive(Drop)]
struct Again {
    nodes: Vec<NodeId>,
    lacking: Vec<NodeId>,
    /// How many of the nodes have left the batch.
    left: usize,
}

impl Again {
    fn new() -> Self {
        Again {
            nodes: Vec::new(),
            lacking: Vec::new(),
            left: 0,
        }
    }

    /// Says whether the node lacked any of those that it didn't see.
    fn note(&mut self, node: NodeId, unseen: Vec<NodeId>, sight: &Sight<'_, '_>) -> bool {
        let before = self.lacking.len();
        for it in unseen {
            if sight.view.lacks(it, sight.waves, sight.wave) {
                self.lacking.push(it);
            }
        }
        let lacked = self.lacking.len() > before;
        if lacked {
            self.nodes.push(node);
        }
        lacked
    }

    /// The batch goes on without this node. Says whether it lacked a result, and so gets another try.
    fn start_over(&mut self, refused: NodeId) -> bool {
        let lacked = self.nodes.len() > self.left && self.nodes.last() == Some(&refused);
        self.nodes.truncate(self.left);
        if lacked {
            self.nodes.push(refused);
            self.left = self.nodes.len();
        }
        lacked
    }
}

fn keep(cells: &Cells<'_, '_>, done: &mut Vec<Done>, mut results: Vec<Done>)
    requires so_far { AreSettled cells.now.jobs.now done.old }
    requires more { AreSettled cells.now.jobs.now results }
    requires listed { Every (IsListed cells.now.jobs.now) results }
    ensures { AreSettled cells.now.jobs.now done.new }
{
    while let Some(result) = results.pop() {
        cells.fill(&result);
        if is_changed(cells.jobs, result.node) {
            done.push(result);
        }
    }
}

/// Another crate's function is optimized only to be inlined.
fn is_changed(jobs: &Jobs<'_, '_>, node: NodeId) -> bool
    requires { node < length jobs.now.jobs }
{
    jobs.plan.node(node).parent.is_none() || jobs.plan.is_instance(node)
}

/// It has a second table of terms.
type Pair<'l> = Box<(Worker<'l>, Terms<'l>)>;

/// A worker that waits, and the declarations that it has.
#[derive(Drop)]
struct Spare<'l> {
    made_with: Arc<&'l Declarations>,
    pair: Pair<'l>,
    ghost same_items: { pair.0.draft.terms.0 ≡ (made_with).now.items },
}

/// Those not in use. There are never more than there are threads.
#[derive(Drop)]
struct Workers<'l> {
    declarations: &'l Declarations,
    /// A lock keeps no facts about its contents, so each spare holds a clone of this, which `take`
    /// compares.
    made_with: Arc<&'l Declarations>,
    spare: Mutex<Vec<Spare<'l>>>,
    misses: Mutex<Misses>,
    ghost same_items: { (made_with).now.items ≡ declarations.now.items },
}

impl<'l> Workers<'l> {
    fn new(declarations: &'l Declarations) -> Self
        ensures { result.declarations.now.items ≡ declarations.now.items }
    {
        Workers {
            declarations,
            made_with: Arc::new(declarations),
            spare: Mutex::new(Vec::new()),
            misses: Mutex::new(Vec::new()),
        }
    }

    fn optimize(
        &self,
        earlier: &Earlier<'_, 'l>,
        nodes: &[NodeId],
        sight: &Sight<'_, '_>,
        again: &mut Again,
    ) -> Vec<Done>
        requires items { self.now.declarations.now.items ≡ earlier.now.jobs.now.terms.now.0 }
        requires nodes { AreBelow (length earlier.now.jobs.now.jobs) nodes.now }
        ensures { AreDone earlier.now.jobs.now earlier.now.finished.now result }
    {
        let mut worker = self.take();
        let (own, terms) = &mut *worker;
        let mut misses = Vec::new();
        let done = optimize_batch(own, terms, earlier, nodes, sight, again, &mut misses);
        if !misses.is_empty() {
            self.misses.lock().append(&mut misses);
        }
        self.give_back(worker);
        done
    }

    fn take(&self) -> Pair<'l>
        ensures { result.0.draft.terms.0 ≡ self.now.declarations.now.items }
    {
        let spare = self.spare.lock().pop();
        match spare {
            Some(spare) if Arc::ptr_eq(&spare.made_with, &self.made_with) => {
                let Spare { made_with: _, pair } = spare;
                pair
            }
            _ => Box::new((
                Worker::new(self.declarations),
                Terms::new(self.declarations),
            )),
        }
    }

    fn give_back(&self, pair: Pair<'l>)
        requires { pair.0.draft.terms.0 ≡ self.now.declarations.now.items }
    {
        let made_with = self.made_with.clone();
        self.spare.lock().push(Spare { made_with, pair });
    }
}

/// If a node is refused, the others are optimized again without it.
fn optimize_batch(
    worker: &mut Worker<'_>,
    spare: &mut Terms<'_>,
    earlier: &Earlier<'_, '_>,
    nodes: &[NodeId],
    sight: &Sight<'_, '_>,
    again: &mut Again,
    misses: &mut Misses,
) -> Vec<Done>
    requires items { SameItems earlier.now.jobs.now.terms.now worker.old.draft.terms }
    requires nodes { AreBelow (length earlier.now.jobs.now.jobs) nodes.now }
    ensures done { AreDone earlier.now.jobs.now earlier.now.finished.now result }
    ensures items { SameItems worker.old.draft.terms worker.new.draft.terms }
{
    let mut left = nodes.to_vec();
    loop {
        let mut in_try = Vec::new();
        match try_batch(worker, spare, earlier, &left, sight, again, &mut in_try) {
            Ok(done) => {
                misses.append(&mut in_try);
                return done;
            }
            Err(index) => {
                if !again.start_over(left[index]) {
                    add_miss(earlier.jobs, left[index], Missed::Refused, misses);
                }
                left.remove(index);
            }
        }
        worker.draft.terms = worker.draft.terms.blank();
    }
}

/// What the passes promise depends on the terms that the worker has at the end. An error is the index
/// of a node that was refused.
fn try_batch(
    worker: &mut Worker<'_>,
    spare: &mut Terms<'_>,
    earlier: &Earlier<'_, '_>,
    nodes: &[NodeId],
    sight: &Sight<'_, '_>,
    again: &mut Again,
    misses: &mut Misses,
) -> Result<Vec<Done>, usize>
    requires items { SameItems earlier.now.jobs.now.terms.now worker.old.draft.terms }
    requires nodes { AreBelow (length earlier.now.jobs.now.jobs) nodes.now }
    ensures done {
        IfOk result λ it. AreDone earlier.now.jobs.now earlier.now.finished.now it
    }
    ensures refused { IfErr result λ index. index < length nodes.now }
    ensures items { SameItems worker.old.draft.terms worker.new.draft.terms }
{
    let mut done = Vec::new();
    for index in 0..nodes.len() {
        if let Some(it) = try_node(worker, spare, earlier, nodes[index], sight, again, misses) {
            done.push(it);
        }
        if !worker.draft.terms.accepts() {
            return Err(index);
        }
    }
    if nodes.is_empty() {
        return Ok(Vec::new());
    }
    Ok(done)
}

fn try_node(
    worker: &mut Worker<'_>,
    spare: &mut Terms<'_>,
    earlier: &Earlier<'_, '_>,
    node: NodeId,
    sight: &Sight<'_, '_>,
    again: &mut Again,
    misses: &mut Misses,
) -> Option<Done>
    requires { node < length earlier.now.jobs.now.jobs }
    ensures listed { IfSome result (IsListed earlier.now.jobs.now) }
    ensures done {
        Works earlier.now worker.old.draft.terms worker.new.draft.terms
          λ w _. IfSome result (IsDone w earlier.now.jobs.now)
    }
    ensures items { KeepsItems worker.old.draft.terms worker.new.draft.terms }
{
    if earlier.are_all() {
        return optimize_again(worker, spare, earlier, node);
    }
    let made = optimize_node(worker, spare, earlier, node);
    let lacked = again.note(node, worker.take_unseen(), sight);
    unless(lacked, made, earlier.jobs, node, misses)
}

/// What a node made while it lacked a result depends on timing, so neither it nor its miss counts.
fn unless(
    lacked: bool,
    made: Result<Done, Missed>,
    jobs: &Jobs<'_, '_>,
    node: NodeId,
    misses: &mut Misses,
) -> Option<Done>
    requires { node < length jobs.now.jobs }
    ensures { IfSome result λ it. made ≡ Ok it }
{
    if lacked {
        return None;
    }
    match made {
        Ok(it) => Some(it),
        Err(why) => {
            add_miss(jobs, node, why, misses);
            None
        }
    }
}
