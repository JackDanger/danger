// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where ways through the body meet. A join's context is known only after its last edge, so the ghost
//! steps that bring each edge to that context are inserted afterwards.

ghost {
  from Rattle.derivation.specs.Handles.Chooser use
    Grows, GrowsButForSteps, HasArrivals, HasStart, IsFor, KeepsEdges
};
ghost { from Rattle.derivation.specs.Handles.Steps use HasJoin, HasRule };
ghost { from Rattle.derivation.specs.Handles.Walk use HasContext };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from native.List use length as vec_len };

use crate::Derivation;
use crate::changes::Change;
use crate::chooser::lifetimes::arrive;
use crate::chooser::losses::{discard_lost_parts, lose_lent_enums};
use crate::chooser::pins::pin_as_in;
use crate::chooser::{Chooser, Input};
use crate::context::{Context, State};
use crate::join::Join;
use crate::set::Set;
use crate::step::{Reason, Rule, Step};
use base::Id;
use body::{Point, Variable};
use borrowck::{LocalLifetime, Moment};

/// The state of the walk where a statement begins.
#[derive(Clone, Copy)]
pub(crate) struct Start {
    pub(crate) point: Point,
    pub(crate) last_change: Id<Change>,
    stuck: Option<Reason>,
    step: usize,
    arrivals: usize,
    begun: usize,
}

/// An edge to a join that isn't finished.
#[derive(Drop)]
pub(crate) struct Arrival {
    target: Point,
    /// The step that takes it, and that step's point.
    step: usize,
    point: Point,
    context: Context,
    last_change: Id<Change>,
}

/// The ghost steps that a join asks of an earlier edge.
#[derive(Drop)]
pub(crate) struct Insertion {
    pub(crate) before: usize,
    pub(crate) late: Vec<Step>,
}

impl Chooser {
    // Statements that contain others

    #[inline]
    pub(crate) fn start(&self) -> Start
        ensures step { result.step ≡ vec_len self.now.steps }
        ensures last_change { result.last_change < self.now.changes.len }
        ensures point { result.point ≡ self.now.point }
        ensures has { result.point.field-0 < self.now.point_count }
    {
        Start {
            point: self.point,
            last_change: self.last_change,
            stuck: self.stuck,
            step: self.steps.len(),
            arrivals: self.arrivals.len(),
            begun: self.begun.len(),
        }
    }

    /// Goes back to the statement's start, for another of its arms.
    pub(crate) fn resume(&mut self, start: Start, context: Context)
        requires start { HasStart self.old start }
        requires context { HasContext self.old.out context }
        ensures { Grows self.old self.new }
    {
        self.context = context;
        self.last_change = start.last_change;
        self.is_reachable = true;
    }

    // Edges

    // Joins
}

/// Keeps a place for the statement's step, until `finish_statement`.
pub(crate) fn open(chooser: &mut Chooser) -> Start
    ensures grows { Grows chooser.old chooser.new }
    ensures step { result.step ≡ vec_len chooser.old.steps }
    ensures start { HasStart chooser.new result }
{
    let start = chooser.start();
    chooser.emit(Rule::Unreachable);
    start
}

pub(crate) fn finish_statement(chooser: &mut Chooser, start: Start, rule: Rule)
    requires start { HasStart chooser.old start }
    requires rule { HasRule chooser.old.point_count chooser.old.out.paths rule }
    ensures { Grows chooser.old chooser.new }
{
    let step = Step::new(
        chooser.point_count,
        &chooser.out.paths,
        rule,
        start.point,
        true,
    );
    chooser.steps[start.step] = step;
    chooser.point = start.point;
    chooser.stuck = start.stuck;
}

/// Removes all of a statement's steps.
pub(crate) fn take_back(chooser: &mut Chooser, start: Start)
    requires { start.step ≤ vec_len chooser.old.steps }
    ensures grows { GrowsButForSteps chooser.old chooser.new }
    ensures steps { vec_len chooser.new.steps ≡ start.step }
{
    chooser.steps.truncate(start.step);
    chooser.arrivals.retain(|edge| edge.step < start.step);
    chooser.insertions.retain(|it| it.before < start.step);
}

pub(crate) fn has_exits(chooser: &Chooser, start: Start) -> bool {
    chooser.arrivals.len() > start.arrivals
}

pub(crate) fn take_context(chooser: &mut Chooser) -> Context
    ensures grows { Grows chooser.old chooser.new }
    ensures context { HasContext chooser.new.out result }
{
    std::mem::replace(&mut chooser.context, Context::new())
}

pub(crate) fn close(chooser: &mut Chooser, input: &Input<'_>, target: Point, moment: Moment)
    requires input { IsFor input.now chooser.old }
    requires target { target.field-0 < chooser.old.point_count }
    ensures { Grows chooser.old chooser.new }
{
    chooser.point = target;
    if chooser.is_reachable {
        arrive(chooser, input, moment);
        go_to(chooser, target, Rule::Close);
    } else {
        chooser.emit(Rule::Close);
    }
}

/// Adds a step that takes an edge.
pub(crate) fn go_to(chooser: &mut Chooser, target: Point, rule: Rule)
    requires { HasRule chooser.old.point_count chooser.old.out.paths rule }
    ensures { Grows chooser.old chooser.new }
{
    let (step, context) = (chooser.steps.len(), take_context(chooser));
    chooser.emit(rule);
    chooser.arrivals.push(Arrival {
        target,
        step,
        point: chooser.point,
        context,
        last_change: chooser.last_change,
    });
    chooser.is_reachable = false;
}

/// The last comes first.
fn take_arrivals(chooser: &mut Chooser, start: Start) -> Vec<Arrival>
    ensures grows { Grows chooser.old chooser.new }
    ensures edges { HasArrivals chooser.new result }
{
    let mut taken = Vec::new();
    for index in (start.arrivals..chooser.arrivals.len()).rev() {
        if chooser.arrivals[index].target == start.point {
            taken.push(chooser.arrivals.remove(index));
        }
    }
    taken
}

fn last_changes(chooser: &Chooser, start: Start) -> Vec<Id<Change>>
    ensures { All (λ end. end < chooser.now.changes.len) result }
{
    let mut ends = Vec::new();
    for index in start.arrivals..chooser.arrivals.len() {
        if chooser.arrivals[index].target == start.point {
            ends.push(chooser.arrivals[index].last_change);
        }
    }
    ends
}

/// A join that lacks one of these still passes its changes on, as an outer loop's head may have it to drop.
fn flagged_variables(input: &Input<'_>) -> Set<Variable> {
    let (function, mut variables) = (input.ranged(), Set::new());
    for place in function.flagged() {
        variables.insert(function.places().root(*place));
    }
    variables
}

/// Goes on from the end of a branch, a switch or a block, if any edge leads there.
pub(crate) fn join_arms(chooser: &mut Chooser, input: &Input<'_>, start: Start) -> Option<Box<Join>>
    requires input { IsFor input.now chooser.old }
    requires start { HasStart chooser.old start }
    ensures grows { Grows chooser.old chooser.new }
    ensures join { IfSome result λ it. HasJoin chooser.new.out.paths it }
{
    let ends = last_changes(chooser, start);
    let edges = take_arrivals(chooser, start);
    let mut joined = join_of(&chooser.out, &edges)?;
    let changed = chooser.changes.summarize(
        &chooser.out.paths,
        start.last_change,
        &ends,
        &joined,
        &flagged_variables(input),
    );
    if edges.len() > 1 {
        lose_lent_enums(chooser, input, start.point, &changed, &mut joined);
        conform_all(chooser, input, edges, &joined);
    }

    chooser.resume(start, joined.clone());
    chooser.last_change = chooser.changes.add_all(start.last_change, &changed);
    Some(Join::new(&chooser.out, &joined, &changed))
}

/// An inner loop starts from the head that it had last time, so nesting isn't exponential.
pub(crate) fn first_head(chooser: &Chooser, point: Point, entry: &Context) -> Context
    requires { HasContext chooser.now.out entry.now }
    ensures { HasContext chooser.now.out result }
{
    let mut head = entry.clone();
    if let Some(previous) = last_head(chooser, point) {
        head.join(&chooser.out.paths, previous);
    }
    head
}

fn last_head(chooser: &Chooser, point: Point) -> Option<&Context>
    ensures { IfSome result (λ head. HasContext chooser.now.out head.now) }
{
    for index in (0..chooser.loop_heads.len()).rev() {
        let (known, head) = &chooser.loop_heads[index];
        if *known == point {
            return Some(head);
        }
    }
    None
}

/// Says whether the edges back to the head have changed it.
pub(crate) fn weaken_head(chooser: &Chooser, start: Start, head: &mut Context) -> bool
    requires { HasContext chooser.now.out head.old }
    ensures { HasContext chooser.now.out head.new }
{
    let mut is_changed = false;
    for index in start.arrivals..chooser.arrivals.len() {
        if chooser.arrivals[index].target == start.point {
            is_changed |= head.join(&chooser.out.paths, &chooser.arrivals[index].context);
        }
    }
    is_changed
}

/// `top` marks the start of an iteration.
pub(crate) fn settle_head(
    chooser: &mut Chooser,
    input: &Input<'_>,
    start: Start,
    top: Id<Change>,
    entry: Context,
    head: Context,
) -> Box<Join>
    requires input { IsFor input.now chooser.old }
    requires start { HasStart chooser.old start }
    requires top { top < chooser.old.changes.len }
    requires entry { HasContext chooser.old.out entry }
    requires head { HasContext chooser.old.out head }
    ensures grows { Grows chooser.old chooser.new }
    ensures join { HasJoin chooser.new.out.paths result }
{
    let ends = last_changes(chooser, start);
    let changed = chooser.changes.summarize(
        &chooser.out.paths,
        top,
        &ends,
        &head,
        &flagged_variables(input),
    );
    chooser.changes.insert_before(top, &changed);

    let mut edges = take_arrivals(chooser, start);
    edges.push(Arrival {
        target: start.point,
        step: start.step,
        point: start.point,
        context: entry,
        last_change: top,
    });
    conform_all(chooser, input, edges, &head);

    let join = Join::new(&chooser.out, &head, &changed);
    chooser.loop_heads.push((start.point, head));
    join
}

pub(crate) fn begun_inside(chooser: &Chooser, start: Start) -> Vec<LocalLifetime> {
    let mut distinct = Vec::new();
    for index in start.begun..chooser.begun.len() {
        let local = chooser.begun[index];
        if !distinct.contains(&local) {
            distinct.push(local);
        }
    }
    distinct
}

fn conform_all(chooser: &mut Chooser, input: &Input<'_>, mut edges: Vec<Arrival>, joined: &Context)
    requires input { IsFor input.now chooser.old }
    requires edges { HasArrivals chooser.old edges }
    requires joined { HasContext chooser.old.out joined.now }
    ensures { Grows chooser.old chooser.new }
{
    while let Some(
        Arrival {
            step,
            point,
            context,
            ..
        },
    ) = edges.pop()
    {
        chooser.point = point;
        chooser.context = context;
        conform(chooser, input, step, joined);
    }
}

/// Inserts, before `step`, the ghost steps that lead from the context to `joined`.
fn conform(chooser: &mut Chooser, input: &Input<'_>, step: usize, joined: &Context)
    requires input { IsFor input.now chooser.old }
    requires step { step < vec_len chooser.old.steps }
    requires joined { HasContext chooser.old.out joined.now }
    ensures { Grows chooser.old chooser.new }
{
    let end = chooser.steps.len();
    let mut forgotten = chooser
        .context
        .variable_set()
        .difference(joined.variable_set());
    while let Some(variable) = forgotten.pop() {
        chooser.discard(input, variable);
    }
    restore_unless_in(chooser, joined);
    discard_lost_parts(chooser, input, joined);
    pin_as_in(chooser, joined);
    for local in joined.alive() {
        chooser.begin(*local);
    }

    if chooser.steps.len() > end {
        let late = chooser.steps.split_off(end);
        chooser.insertions.push(Insertion { before: step, late });
    }
}

fn restore_unless_in(chooser: &mut Chooser, joined: &Context)
    ensures { KeepsEdges chooser.old chooser.new }
{
    for index in (0..chooser.context.may_be().len()).rev() {
        let states = chooser.context.may_be();
        if index < states.len()
            && let (path, State::InvariantBroken) = states[index]
            && !joined.has_state(&chooser.out.paths, path, State::InvariantBroken)
        {
            chooser.restore(path);
        }
    }
}

fn join_of(out: &Derivation, edges: &[Arrival]) -> Option<Context>
    requires { All (λ edge. HasContext out.now edge.context) edges.now }
    ensures { IfSome result (HasContext out.now) }
{
    let mut joined = edges.first()?.context.clone();
    for index in 1..edges.len() {
        joined.join(&out.paths, &edges[index].context);
    }
    Some(joined)
}
