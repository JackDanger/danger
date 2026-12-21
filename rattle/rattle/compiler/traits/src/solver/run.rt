// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Carrying out what the solver left for later.

ghost { from Rattle.stack.specs.Machine use CanResume, Goes, GoesOn, lifted };
ghost { from Rattle.traits.specs.Assumptions use HasFound };
ghost {
  from Rattle.traits.specs.Pending use CanBuild, CanStart, IsBuilt, IsFinding, IsSolving, start_of
};
ghost {
  from Rattle.traits.specs.Running use
    Answers, IsFound, IsProgress, after_finding, after_rounds, after_solving, innermost, running
};
ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost {
  from Rattle.traits.types use
    solver-pending-Search as Search, solver-pending-Task as Task, solver-run-Answer as Answer,
    solver-run-Frame as Frame
};
ghost { from Rattle.types.specs.Known use IsTrait };
ghost { from Rattle.types.specs.Ranges use AddsGoals, HasGoalsFrom, KeepsFirst };
ghost { from Rattle.types.specs.Table use Has, HasAny };

use super::failures::Failures;
use super::pending::{
    Building, Finding, Holding, Outcome, Search, Solving, Subgoals, Task, Trial, Unchosen, Wanted,
};
use super::rivals::{Rivals, Screening};
use super::rounds::Rounds;
use super::{Found, Progress, Solver};
use crate::assumed::Declared;
use crate::parts::{if_decided, require_own_part};
use stack::{Machine, Step};
use std::mem;
use types::proved::Inference;
use types::{Goal, Ty};

/// The inference and the goals are the innermost solver's.
#[derive(Drop)]
struct Run<'s, 'a> {
    outermost: &'s Solver<'a>,
    nested: &'s mut Option<Box<Solver<'a>>>,
    inference: &'s mut Inference,
    goals: &'s mut Vec<Goal>,
    failures: &'s mut Failures,
}

/// What waits for a task.
#[derive(Drop)]
enum Frame<'a> {
    /// For the current goal.
    Rounds(Box<Rounds>),
    /// For the bound's witness.
    Bound(Subgoals, Holding),
    /// For the trial's witness.
    Trial(Box<Building<'a>>, Trial),
    /// For its subgoals.
    Declared(Box<Declared>),
    /// For the goals of a nested solver's assumptions.
    Assuming(Box<Outer<'a>>),
    /// For a nested solver to decide this unknown.
    Choosing(Box<Outer<'a>>, Ty),
    /// For the goals of a rival impl's bounds.
    Screening(Box<Paused<'a>>),
}

/// What is set aside during a screening, which has a solver of its own.
#[derive(Drop)]
struct Paused<'a> {
    rivals: Box<Rivals>,
    screening: Screening,
    nested: Option<Box<Solver<'a>>>,
}

/// What is set aside while a nested solver runs.
#[derive(Drop)]
struct Outer<'a> {
    subgoals: Subgoals,
    wanted: Wanted,
    unchosen: Box<Unchosen<'a>>,
    nested: Option<Box<Solver<'a>>>,
    inference: Inference,
    goals: Vec<Goal>,
}

/// A search gives what it found, and any other task its progress.
#[derive(Clone, Copy)]
enum Answer {
    Progress(Progress),
    Found(Found),
}

type Next<'a> = Step<Task<'a>, Frame<'a>, Answer>;

impl Answer {
    fn progress(self) -> Progress
        requires { IsProgress self }
    {
        match self {
            Answer::Progress(progress) => progress,
            Answer::Found(_) => unreachable!(),
        }
    }

    fn found(self) -> Found
        requires { IsFound self }
        ensures { self ≡ Answer.Found result }
    {
        match self {
            Answer::Found(found) => found,
            Answer::Progress(_) => unreachable!(),
        }
    }
}

impl<'a> Solver<'a> {
    #[inline]
    pub(super) fn finish_solving(
        &self,
        inference: &mut Inference,
        solving: Solving<'a>,
        goals: &mut Vec<Goal>,
    ) -> Progress
        requires ready { IsReady self.now inference.old }
        requires has {
            (start : _) × HasGoalsFrom inference.old.table start goals.old
            × IsSolving self.now inference.old start goals.old solving
        }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals {
            (before : _)
            → AddsGoals inference.old.table before goals.old
            → IsSolving self.now inference.old (length before) goals.old solving
            → AddsGoals inference.new.table before goals.new
        }
    {
        match solving {
            Outcome::Ready(progress) => progress,
            Outcome::Needs(task) => self.run(inference, task, goals).progress(),
        }
    }

    #[inline]
    pub(super) fn finish_finding(
        &self,
        inference: &mut Inference,
        finding: Finding<'a>,
        goals: &mut Vec<Goal>,
    ) -> Found
        requires ready { IsReady self.now inference.old }
        requires has {
            (before : _) × AddsGoals inference.old.table before goals.old
            × IsFinding self.now inference.old before goals.old finding
        }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals {
            (before : _)
            → AddsGoals inference.old.table before goals.old
            → IsFinding self.now inference.old before goals.old finding
            → AddsGoals inference.new.table before goals.new
        }
        ensures has { HasFound inference.new.table result }
    {
        match finding {
            Outcome::Ready(found) => found,
            Outcome::Needs(search) => self.run(inference, Task::Search(search), goals).found(),
        }
    }

    #[inline(never)]
    fn run(&self, inference: &mut Inference, task: Task<'a>, goals: &mut Vec<Goal>) -> Answer
        requires ready { IsReady self.now inference.old }
        requires goals { HasGoalsFrom inference.old.table (start_of task) goals.old }
        requires task { CanStart self.now inference.old 0 goals.old task }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { HasGoalsFrom inference.new.table (start_of task) goals.new }
        ensures kept { KeepsFirst (start_of task) goals.old goals.new }
        ensures answers { Answers inference.new.table task result }
    {
        let mut run = Run {
            outermost: self,
            nested: &mut None,
            failures: &mut Failures::new(self, inference),
            inference,
            goals,
        };
        stack::run(&mut run, task)
    }

    #[inline]
    fn build_unless_ended(
        &self,
        inference: &mut Inference,
        building: Box<Building<'a>>,
        trial: Trial,
        found: Option<Ty>,
        is_ended: bool,
        next: &mut Vec<Goal>,
    ) -> Finding<'a>
        requires building { CanBuild self.now.items.now inference.old.table building }
        requires trial {
            IsTrait self.now.items.now trial.trait_id × Has inference.old.table trial.ty
        }
        requires found { HasAny inference.old.table found }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { IsFinding self.now inference.new next.old next.new result }
    {
        if is_ended {
            return Outcome::Ready(Found::Nothing);
        }
        self.build(inference, building, trial, found, next)
    }

    fn build(
        &self,
        inference: &mut Inference,
        mut building: Box<Building<'a>>,
        trial: Trial,
        found: Option<Ty>,
        next: &mut Vec<Goal>,
    ) -> Finding<'a>
        requires building { CanBuild self.now.items.now inference.old.table building }
        requires trial {
            IsTrait self.now.items.now trial.trait_id × Has inference.old.table trial.ty
        }
        requires found { HasAny inference.old.table found }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { IsFinding self.now inference.new next.old next.new result }
        ensures built { IsBuilt result }
    {
        let advanced = match &mut *building {
            Building::Impl(using) => self.use_found(inference, using, found, next),
            Building::BuiltIn(requiring) => self.require_found(
                inference,
                requiring,
                trial.trait_id,
                trial.ty,
                found,
                next,
            ),
        };
        match advanced {
            Outcome::Ready(witness) => Outcome::Ready(Found::Witness(witness)),
            Outcome::Needs(trial) => Outcome::Needs(Search::Trial(building, trial)),
        }
    }
}

impl<'a> Machine<Task<'a>> for Run<'_, 'a> {
    type Frame = Frame<'a>;

    type Value = Answer;

    ghost contract = { lifted running };

    fn start(&mut self, task: Task<'a>) -> Next<'a> {
        let solver = innermost(self.outermost, self.nested);
        match task {
            Task::Goals(subgoals) => {
                // Each goal may take a round of its own.
                let depth = solver.items().limits().search_depth() as usize;
                let count = self.goals.len().saturating_sub(subgoals.start);
                let mut rounds = Rounds::new(subgoals, depth.saturating_add(count));
                match solver.solve_rounds(self.inference, &mut rounds, self.goals) {
                    Outcome::Ready(progress) => Step::Done(Answer::Progress(progress)),
                    Outcome::Needs(task) => Step::Call(task, Frame::Rounds(Box::new(rounds))),
                }
            }
            Task::Bound(subgoals, holding, search) => Step::Call(
                Task::Search(search),
                Frame::Bound(subgoals, holding),
            ),
            Task::Part(subgoals, wanted, unchosen) => self.nest(subgoals, wanted, unchosen),
            Task::Search(Search::Trial(building, trial)) => self.try_once(building, trial),
            Task::Search(Search::Declared(declared)) => Step::Call(
                Task::Goals(declared.subgoals()),
                Frame::Declared(declared),
            ),
            Task::Search(Search::Rivals(rivals)) => self.screen(rivals),
        }
    }

    fn resume(&mut self, frame: Frame<'a>, answer: Answer) -> Next<'a> {
        let solver = innermost(self.outermost, self.nested);
        match frame {
            Frame::Rounds(mut rounds) => {
                let progress = answer.progress();
                let outcome = solver.resume_rounds(
                    self.inference,
                    &mut rounds,
                    progress,
                    self.goals,
                );
                after_rounds(outcome, rounds)
            }
            Frame::Bound(subgoals, holding) => {
                let found = answer.found();
                let progress = solver.settle_bound(self.inference, holding, found, self.goals);
                after_solving(subgoals.after(progress, self.goals))
            }
            Frame::Trial(building, trial) => {
                self.failures.stop_if_unsure(answer.found());
                let is_ended = trial.is_ended_by(answer.found());
                let found = trial.end(solver.asker, self.inference, answer.found(), self.goals);
                self.failures.note(solver, self.inference, &trial, found);
                after_finding(solver.build_unless_ended(
                    self.inference,
                    building,
                    trial,
                    found,
                    is_ended,
                    self.goals,
                ))
            }
            Frame::Declared(declared) => {
                self.goals.truncate(declared.subgoals().start);
                after_finding(solver.choose_declared(
                    self.inference,
                    Box::into_inner(declared),
                    self.goals,
                ))
            }
            Frame::Assuming(outer) => {
                self.goals.clear();
                let (item, index) = (outer.unchosen.item, outer.unchosen.index);
                let ty = require_own_part(self.inference, item, index, self.goals);
                let subgoals = Subgoals::afresh(self.outermost.items(), self.inference, 0);
                Step::Call(Task::Goals(subgoals), Frame::Choosing(outer, ty))
            }
            Frame::Choosing(outer, ty) => self.unnest(outer, ty, answer),
            Frame::Screening(paused) => self.end_screening(paused, answer),
        }
    }
}

impl<'a> Run<'_, 'a> {
    fn try_once(&mut self, building: Box<Building<'a>>, trial: Trial) -> Next<'a>
        requires { running.Pre self.old (Task.Search (Search.Trial building trial)) }
        ensures {
            Goes running self.old (Task.Search (Search.Trial building trial)) self.new result
        }
    {
        let solver = innermost(self.outermost, self.nested);
        if self.failures.has(solver, &trial) {
            return after_finding(solver.build(self.inference, building, trial, None, self.goals));
        }
        if let Some(known) = solver.recall_trial(self.inference, &trial) {
            return after_finding(solver.build(self.inference, building, trial, known, self.goals));
        }
        let asked = trial.asked(self.inference);
        match solver.find(self.inference, &asked, self.goals) {
            Outcome::Ready(found) => {
                self.failures.stop_if_unsure(found);
                let is_ended = trial.is_ended_by(found);
                let found = trial.end(solver.asker, self.inference, found, self.goals);
                after_finding(solver.build_unless_ended(
                    self.inference,
                    building,
                    trial,
                    found,
                    is_ended,
                    self.goals,
                ))
            }
            // Trials are repeated, so a screening waits for the goal that this one becomes.
            Outcome::Needs(Search::Rivals(_)) => {
                let found = trial.end(solver.asker, self.inference, Found::Unsure, self.goals);
                after_finding(solver.build(self.inference, building, trial, found, self.goals))
            }
            Outcome::Needs(search) => Step::Call(
                Task::Search(search),
                Frame::Trial(building, trial),
            ),
        }
    }

    #[cold]
    fn nest(&mut self, subgoals: Subgoals, wanted: Wanted, unchosen: Box<Unchosen<'a>>) -> Next<'a>
        requires { running.Pre self.old (Task.Part subgoals wanted unchosen) }
        ensures { Goes running self.old (Task.Part subgoals wanted unchosen) self.new result }
    {
        let waiting = innermost(self.outermost, self.nested);
        let (mut scratch, mut goals) = (Inference::new(), Vec::new());
        let solver = Solver::nested(
            waiting.items(),
            waiting.impls(),
            &mut scratch,
            unchosen.item,
            unchosen.nesting,
            &mut goals,
        );
        let first = Subgoals::afresh(waiting.items(), &scratch, 0);

        let outer = Outer {
            subgoals,
            wanted,
            unchosen,
            nested: mem::replace(self.nested, Some(Box::new(solver))),
            inference: mem::replace(self.inference, scratch),
            goals: mem::replace(self.goals, goals),
        };
        Step::Call(Task::Goals(first), Frame::Assuming(Box::new(outer)))
    }

    #[cold]
    fn unnest(&mut self, outer: Box<Outer<'a>>, ty: Ty, answer: Answer) -> Next<'a>
        requires { CanResume running (Frame.Choosing outer ty) self.old answer }
        ensures { GoesOn running (Frame.Choosing outer ty) self.old answer self.new result }
    {
        let outer = Box::into_inner(outer);
        let is_solved = answer.progress() == Progress::Solved && self.goals.is_empty();
        let scratch = mem::replace(self.inference, outer.inference);
        *self.goals = outer.goals;
        drop(mem::replace(self.nested, outer.nested));

        let witness = if_decided(&scratch, is_solved, ty);
        if scratch.take_flaw() {
            self.inference.note_flaw();
        }
        if let Some(limit) = scratch.limit_reached() {
            self.inference.give_up_at(limit);
        }
        let part = outer
            .unchosen
            .instance(&scratch, witness, self.inference, self.goals);
        let progress = outer.wanted.settle(self.inference, part);
        after_solving(outer.subgoals.after(progress, self.goals))
    }

    #[cold]
    fn screen(&mut self, rivals: Box<Rivals>) -> Next<'a>
        requires { running.Pre self.old (Task.Search (Search.Rivals rivals)) }
        ensures { Goes running self.old (Task.Search (Search.Rivals rivals)) self.new result }
    {
        let waiting = innermost(self.outermost, self.nested);
        let (screening, solver) = waiting.begin_screening(self.inference, &rivals, self.goals);
        let paused = Paused {
            rivals,
            screening,
            nested: mem::replace(self.nested, Some(Box::new(solver))),
        };
        Step::Call(
            Task::Goals(screening.subgoals),
            Frame::Screening(Box::new(paused)),
        )
    }

    #[cold]
    fn end_screening(&mut self, paused: Box<Paused<'a>>, answer: Answer) -> Next<'a>
        requires { CanResume running (Frame.Screening paused) self.old answer }
        ensures { GoesOn running (Frame.Screening paused) self.old answer self.new result }
    {
        let Paused {
            rivals,
            screening,
            nested,
        } = Box::into_inner(paused);
        let is_ruled_out = screening.end(self.inference, answer.progress(), self.goals);
        drop(mem::replace(self.nested, nested));

        let solver = innermost(self.outermost, self.nested);
        let rivals = Box::into_inner(rivals);
        after_finding(solver.after_screening(self.inference, rivals, is_ruled_out, self.goals))
    }
}

#[inline]
fn innermost<'s, 'a>(
    outermost: &'s Solver<'a>,
    nested: &'s Option<Box<Solver<'a>>>,
) -> &'s Solver<'a>
    ensures { result.now ≡ innermost outermost.now nested.now }
{
    match nested {
        Some(solver) => solver.as_ref(),
        None => outermost,
    }
}

#[inline]
fn after_rounds(outcome: Solving<'_>, rounds: Box<Rounds>) -> Next<'_>
    ensures { result ≡ after_rounds outcome rounds }
{
    match outcome {
        Outcome::Ready(progress) => Step::Done(Answer::Progress(progress)),
        Outcome::Needs(task) => Step::Call(task, Frame::Rounds(rounds)),
    }
}

#[inline]
fn after_solving(outcome: Solving<'_>) -> Next<'_>
    ensures { result ≡ after_solving outcome }
{
    match outcome {
        Outcome::Ready(progress) => Step::Done(Answer::Progress(progress)),
        Outcome::Needs(task) => Step::Tail(task),
    }
}

#[inline]
fn after_finding(outcome: Finding<'_>) -> Next<'_>
    ensures { result ≡ after_finding outcome }
{
    match outcome {
        Outcome::Ready(found) => Step::Done(Answer::Found(found)),
        Outcome::Needs(search) => Step::Tail(Task::Search(search)),
    }
}
