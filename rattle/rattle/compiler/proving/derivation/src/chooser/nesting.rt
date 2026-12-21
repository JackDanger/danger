// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The walk through nested bodies. A statement waits on the heap while one of its bodies is walked.

ghost { from Rattle.body.specs.Ranges use HasPoint };
ghost {
  from Rattle.derivation.specs.Handles.Chooser use CanWalkIn, Grows, GrowsButForSteps, IsFor
};
ghost { from Rattle.derivation.specs.Handles.Frames use CanEnd, kept_at_end };
ghost { from Rattle.derivation.specs.Handles.Input use body_of };
ghost { from native.List use length as vec_len };

use crate::chooser::by_hand::{
    Attempt, Handover, begin_attempt, begin_handover, cause_at, end_attempt, leave_to_author,
};
use crate::chooser::control::Waiting;
use crate::chooser::lifetimes::{end_dead_lifetimes, follow_path};
use crate::chooser::{Chooser, Input};
use body::{Body, Point};
use stack::{Machine, Step, run};

/// What is left of a body.
#[derive(Clone, Copy)]
pub(crate) struct Rest<'a> {
    input: &'a Input<'a>,
    next: Point,
    end: Point,
}

impl<'a> Rest<'a> {
    fn of(input: &'a Input<'a>, body: Body) -> Self
        ensures input { result.input.now ≡ input.now }
        ensures next { result.next.field-0 ≡ body.field-0.start }
        ensures end { result.end.field-0 ≡ body.field-0.end }
    {
        Rest {
            input,
            next: body.start(),
            end: body.end(),
        }
    }
}

/// What follows a statement's rule.
#[derive(Clone, Copy)]
pub(crate) enum Ending {
    /// Inside a proof by hand.
    Nothing,
    Attempt(Attempt),
    Handover(Handover),
}

#[derive(Drop)]
pub(crate) struct Frame<'a> {
    point: Point,
    waiting: Waiting<'a>,
    ending: Ending,
    /// Of the body around the statement.
    rest: Rest<'a>,
}

impl<'a> Machine<Rest<'a>> for Chooser {
    ghost { from Rattle.derivation.specs.Handles.Frames use walking };
    ghost { from Rattle.stack.specs.Machine use lifted };

    type Frame = Frame<'a>;

    type Value = ();

    ghost contract = { lifted walking };

    /// Code that control can't reach gets no steps.
    fn start(&mut self, body: Rest<'a>) -> Step<Rest<'a>, Frame<'a>, ()> {
        let (input, mut point) = (body.input, body.next);
        while self.is_reachable && point != body.end {
            let (statement, next) = input.step(point, body.end);
            self.point = point;
            let ending = self.begin_statement(input, point);
            if let Some((inner, waiting)) = self.apply_rule(input, point, statement) {
                let frame = Frame {
                    point,
                    waiting,
                    ending,
                    rest: Rest { next, ..body },
                };
                return Step::Call(Rest::of(input, inner), frame);
            }
            self.end_statement(input, point, ending);
            point = next;
        }
        Step::Done(())
    }

    fn resume(&mut self, frame: Frame<'a>, _: ()) -> Step<Rest<'a>, Frame<'a>, ()> {
        let Frame {
            point,
            waiting,
            ending,
            rest,
        } = frame;
        if let Some((inner, again)) = self.go_on(rest.input, point, waiting) {
            let next = Frame {
                point,
                waiting: again,
                ending,
                rest,
            };
            return Step::Call(Rest::of(rest.input, inner), next);
        }
        self.end_statement(rest.input, point, ending);
        Step::Tail(rest)
    }
}

impl Chooser {
    pub(crate) fn body(&mut self, input: &Input<'_>, body: Body)
        requires input { IsFor input.now self.old }
        requires body { CanWalkIn input.now self.old body }
        ensures { Grows self.old self.new }
    {
        run(self, Rest::of(input, body));
    }

    #[inline]
    fn begin_statement(&mut self, input: &Input<'_>, point: Point) -> Ending
        requires input { IsFor input.now self.old }
        requires point { HasPoint (body_of input.now) point }
        ensures grows { Grows self.old self.new }
        ensures ending {
            CanEnd self.new.point_count (vec_len self.new.steps) self.new.changes.len result
        }
        ensures steps { vec_len self.old.steps ≤ kept_at_end (vec_len self.new.steps) result }
    {
        end_dead_lifetimes(self, input, input.solved.before(point));
        if input.solution.depends_on_path() {
            follow_path(self, input, input.solved.before(point));
        }

        if self.outer_lifetimes.is_some() {
            return Ending::Nothing;
        }
        if self.last_uses.has_death(point) {
            self.discard_dead_locals(input);
        }
        match cause_at(self, point) {
            Some(cause) => Ending::Handover(begin_handover(self, cause)),
            None => Ending::Attempt(begin_attempt(self)),
        }
    }

    #[inline]
    fn end_statement(&mut self, input: &Input<'_>, point: Point, ending: Ending)
        requires input { IsFor input.now self.old }
        requires point { HasPoint (body_of input.now) point }
        requires ending {
            CanEnd self.old.point_count (vec_len self.old.steps) self.old.changes.len ending
        }
        ensures grows { GrowsButForSteps self.old self.new }
        ensures steps { kept_at_end (vec_len self.old.steps) ending ≤ vec_len self.new.steps }
    {
        match ending {
            Ending::Nothing => {}
            Ending::Attempt(attempt) => end_attempt(self, input, point, attempt),
            Ending::Handover(handover) => leave_to_author(self, point, handover),
        }
    }
}
