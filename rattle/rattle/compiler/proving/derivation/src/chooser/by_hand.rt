// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How much of a body is proved by hand.
//!
//! An author is given whole variables, and has to give them back at the statement's end. So a proof by
//! hand covers the smallest statement that allows that. One walk finds it, and the next writes its step.

ghost { from Rattle.body.specs.Ranges use HasPoint };
ghost { from Rattle.body.specs.Reading use read };
ghost { from Rattle.derivation.specs.Handles.Chooser use Grows, GrowsButForSteps, IsFor };
ghost { from Rattle.derivation.specs.Handles.Input use body_of };
ghost { from RattleLemmas.Options use ForSome, IfSome };
ghost { from native.List use length as vec_len };

use crate::chooser::joins::{Start, has_exits, take_back};
use crate::chooser::lifetimes::stop_holding;
use crate::chooser::{Chooser, Input};
use crate::context::State;
use crate::join::Join;
use crate::mentions::mentioned_at;
use crate::set::Set;
use crate::step::{Cause, Obstacle, Reason, Rule};
use body::{Point, Ranged, Rvalue, Statement};

/// What the walk had before it tried a statement's rule.
#[derive(Clone, Copy)]
pub(crate) struct Attempt {
    start: Start,
    outer: Option<Cause>,
    first_busy: usize,
}

/// The same, before a statement that is left to its author.
#[derive(Clone, Copy)]
pub(crate) struct Handover {
    start: Start,
    outer_lifetimes: usize,
    unplaced: Option<Cause>,
    cause: Cause,
}

impl Chooser {
    /// A block that its author asks for is never widened.
    #[cold]
    fn place(&mut self, point: Point, cause: Cause, obstacle: Option<Obstacle>)
        requires { cause.point.field-0 < self.old.point_count }
        ensures { Grows self.old self.new }
    {
        let explained = Cause {
            obstacle: cause.obstacle.or(obstacle),
            ..cause
        };
        if obstacle.is_none() {
            self.by_hand.push((point, cause));
        } else if cause.reason == Reason::Requested {
            self.failure = self.failure.or(Some(explained));
        } else {
            self.unplaced = Some(explained);
        }
    }
}

#[inline]
pub(crate) fn begin_attempt(chooser: &mut Chooser) -> Attempt
    ensures grows { Grows chooser.old chooser.new }
    ensures start { result.start.point.field-0 < chooser.new.point_count }
    ensures outer { ForSome result.outer λ it. it.point.field-0 < chooser.new.point_count }
{
    let (start, outer, first_busy) = (chooser.start(), chooser.unplaced.take(), chooser.busy.len());
    chooser
        .context
        .push_busy_variables(&chooser.out.paths, &mut chooser.busy);

    chooser.stuck = None;
    Attempt {
        start,
        outer,
        first_busy,
    }
}

/// If the statement's rule or one inside it has failed, the statement is left to its author, or else
/// one around it is.
#[inline]
pub(crate) fn end_attempt(chooser: &mut Chooser, input: &Input<'_>, point: Point, attempt: Attempt)
    requires input { IsFor input.now chooser.old }
    requires point { HasPoint (body_of input.now) point }
    requires start { attempt.start.point.field-0 < chooser.old.point_count }
    requires outer { ForSome attempt.outer λ it. it.point.field-0 < chooser.old.point_count }
    ensures { Grows chooser.old chooser.new }
{
    let Attempt {
        start,
        outer,
        first_busy,
    } = attempt;
    note_failure(chooser, input, point);

    if let Some(cause) = chooser.unplaced.take() {
        let obstacle = find_obstacle(chooser, input, start, first_busy);
        chooser.place(point, cause, obstacle);
    }
    keep_unplaced(chooser, outer);
    chooser.busy.truncate(first_busy);
}

#[inline]
fn note_failure(chooser: &mut Chooser, input: &Input<'_>, point: Point)
    requires input { IsFor input.now chooser.old }
    requires point { HasPoint (body_of input.now) point }
    ensures { Grows chooser.old chooser.new }
{
    if input.is_by_hand(point) {
        chooser.stuck = Some(Reason::Requested);
    }
    if let Some(reason) = chooser.stuck {
        chooser.unplaced = Some(Cause::new(reason, point));
    }
}

/// The first cause that has no place stays.
#[inline]
fn keep_unplaced(chooser: &mut Chooser, earlier: Option<Cause>)
    requires { ForSome earlier λ it. it.point.field-0 < chooser.old.point_count }
    ensures { Grows chooser.old chooser.new }
{
    if earlier.is_some() {
        chooser.unplaced = earlier;
    }
}

#[cold]
fn find_obstacle(
    chooser: &mut Chooser,
    input: &Input<'_>,
    start: Start,
    first_busy: usize,
) -> Option<Obstacle>
    requires input { IsFor input.now chooser.old }
    requires start { HasPoint (body_of input.now) start.point }
    ensures { Grows chooser.old chooser.new }
{
    let function = input.ranged();
    for index in start.point.index()..function.end_of(start.point).index() {
        match *function.statement(Point::from_index(index)) {
            Statement::Return(_) => return Some(Obstacle::Returns),
            Statement::Await(..) => return Some(Obstacle::Awaits),
            _ => {}
        }
    }
    if has_exits(chooser, start) {
        return Some(Obstacle::Exits);
    } else if !has_ordinary_start(function, start.point) {
        return Some(Obstacle::UnusualStart);
    }

    chooser
        .context
        .push_busy_variables(&chooser.out.paths, &mut chooser.busy);
    let mentioned = mentioned_at(function, start.point);
    let mut busy = chooser.busy.iter().skip(first_busy);
    let (_, state) = *busy.find(|it| mentioned.contains(&it.0))?;
    stop_holding_for(chooser, state);
    Some(Obstacle::BusyVariable)
}

fn stop_holding_for(chooser: &mut Chooser, state: State)
    ensures { Grows chooser.old chooser.new }
{
    if let State::Lent(_, Some(local)) = state {
        stop_holding(chooser, local);
    }
}

pub(crate) fn cause_at(chooser: &Chooser, point: Point) -> Option<Cause>
    ensures { IfSome result λ it. it.point.field-0 < chooser.now.point_count }
{
    for (statement, cause) in chooser.by_hand.as_slice() {
        if *statement == point {
            return Some(*cause);
        }
    }
    None
}

pub(crate) fn begin_handover(chooser: &mut Chooser, cause: Cause) -> Handover
    requires { cause.point.field-0 < chooser.old.point_count }
    ensures cause { result.cause ≡ cause }
    ensures unplaced { ForSome result.unplaced λ it. it.point.field-0 < chooser.new.point_count }
    ensures grows { Grows chooser.old chooser.new }
    ensures step { result.start.step ≡ vec_len chooser.old.steps }
    ensures last_change { result.start.last_change < chooser.new.changes.len }
{
    let (start, outer_lifetimes) = (chooser.start(), chooser.context.alive().len());
    chooser.outer_lifetimes = Some(outer_lifetimes);
    Handover {
        start,
        outer_lifetimes,
        unplaced: chooser.unplaced,
        cause,
    }
}

/// Replaces a statement's steps by the context that they lead to.
pub(crate) fn leave_to_author(chooser: &mut Chooser, point: Point, handover: Handover)
    requires point { point.field-0 < chooser.old.point_count }
    requires cause { handover.cause.point.field-0 < chooser.old.point_count }
    requires unplaced { ForSome handover.unplaced λ it. it.point.field-0 < chooser.old.point_count }
    requires step { handover.start.step ≤ vec_len chooser.old.steps }
    requires last_change { handover.start.last_change < chooser.old.changes.len }
    ensures grows { GrowsButForSteps chooser.old chooser.new }
    ensures steps { handover.start.step ≤ vec_len chooser.new.steps }
{
    let Handover {
        start,
        outer_lifetimes,
        unplaced,
        cause,
    } = handover;
    chooser.outer_lifetimes = None;
    chooser.unplaced = unplaced;

    take_back(chooser, start);
    chooser.point = point;
    let mut after = None;
    if chooser.is_reachable {
        let alive = chooser.context.alive().to_vec();
        for position in outer_lifetimes..alive.len() {
            chooser.emit(Rule::BeginLifetime(alive[position]));
        }
        let changed = chooser.changes.summarize(
            &chooser.out.paths,
            start.last_change,
            &[chooser.last_change],
            &chooser.context,
            &Set::new(),
        );
        after = Some(Join::new(&chooser.out, &chooser.context, &changed));
    }
    chooser.emit(Rule::ByHand(cause, after));
}

/// A proof by hand can't be empty, or begin with an exit or a table.
fn has_ordinary_start(function: Ranged<'_>, outer: Point) -> bool
    requires { HasPoint (read function) outer }
{
    for index in outer.index()..function.end_of(outer).index() {
        match *function.statement(Point::from_index(index)) {
            Statement::Scope(..) | Statement::Block(_) | Statement::Note(_) => {}
            Statement::Exit(_) | Statement::Assign(_, Rvalue::ToTable(..)) => return false,
            _ => return true,
        }
    }
    false
}
