// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Solving a list of goals.

ghost { from Rattle.traits.specs.Pending use IfNeeds, IsNextOf };
ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Ranges use HasGoals, HasGoalsFrom, KeepsFirst };

use super::pending::{Outcome, Solving, Subgoals};
use super::{Progress, Solver};
use base::SmallVec;
use types::Goal;
use types::proved::Inference;

/// Retries the goals for as long as one gets solved, and leaves the stuck ones. It stops at the first
/// that fails or is given up on, or after too many rounds, and then leaves none.
#[derive(Drop)]
pub(super) struct Rounds {
    subgoals: Subgoals,
    rounds_left: usize,
    round: SmallVec<Goal>,
    /// How many of this round's goals have been tried.
    tried: usize,
    is_worth_another: bool,
}

impl Rounds {
    pub(super) fn new(subgoals: Subgoals, rounds_left: usize) -> Self
        ensures { (result.subgoals ≡ subgoals) × (result.round ≡ []) }
    {
        Rounds {
            subgoals,
            rounds_left,
            round: SmallVec::new(),
            tried: 0,
            is_worth_another: true,
        }
    }

    /// Gives the final outcome, if there is no next round.
    fn begin_round(&mut self, inference: &Inference, stack: &mut Vec<Goal>) -> Option<Progress>
        requires { self.old.subgoals.start ≤ length stack.old }
        ensures same { self.new.subgoals ≡ self.old.subgoals }
        ensures kept { KeepsFirst self.old.subgoals.start stack.old stack.new }
        ensures goals {
            (table : _)
            → HasGoals table self.old.round
            → HasGoalsFrom table self.old.subgoals.start stack.old
            → HasGoals table self.new.round
              × HasGoalsFrom table self.old.subgoals.start stack.new
        }
    {
        let start = self.subgoals.start;
        if !self.is_worth_another {
            return Some(Progress::Solved);
        }
        if self.rounds_left == 0 {
            inference.give_up();
            stack.truncate(start);
            return Some(Progress::GaveUp);
        }
        if stack.len() <= start {
            return Some(Progress::Solved);
        }

        self.round = SmallVec::from_slice(&stack[start..]);
        stack.truncate(start);
        self.rounds_left -= 1;
        self.tried = 0;
        self.is_worth_another = false;
        None
    }

    /// Takes the current goal's outcome. It is false if that is the final one.
    fn go_past(&mut self, progress: Progress, stack: &mut Vec<Goal>) -> bool
        requires start { self.old.subgoals.start ≤ length stack.old }
        requires left { self.old.tried < length self.old.round }
        ensures same { (self.new.subgoals ≡ self.old.subgoals) × (self.new.round ≡ self.old.round) }
        ensures kept { KeepsFirst self.old.subgoals.start stack.old stack.new }
        ensures goals {
            (table : _)
            → HasGoals table self.old.round
            → HasGoalsFrom table self.old.subgoals.start stack.old
            → HasGoalsFrom table self.old.subgoals.start stack.new
        }
    {
        let round = self.round.as_slice();
        match progress {
            Progress::Solved => self.is_worth_another = true,
            Progress::Stuck => stack.push(round[self.tried]),
            Progress::Failed | Progress::GaveUp => {
                stack.truncate(self.subgoals.start);
                return false;
            }
        }
        self.tried += 1;
        true
    }
}

impl<'a> Solver<'a> {
    /// Whether all of the goals hold, with none left stuck. The list goes back to `inference`.
    #[inline]
    pub fn solve_fully(&self, inference: &mut Inference, goals: Vec<Goal>) -> bool
        requires ready { IsReady self.now inference.old }
        requires goals { HasGoals inference.old.table goals }
        ensures { Continues self.now inference.old inference.new }
    {
        if goals.is_empty() {
            inference.return_goals(goals);
            return true;
        }
        self.solve_all(inference, goals) == Progress::Solved
    }

    /// If a goal needs a task, its outcome goes to `resume_rounds`.
    pub(super) fn solve_rounds(
        &self,
        inference: &mut Inference,
        rounds: &mut Rounds,
        stack: &mut Vec<Goal>,
    ) -> Solving<'a>
        requires ready { IsReady self.now inference.old }
        requires start { rounds.old.subgoals.start ≤ length stack.old }
        requires goals {
            HasGoalsFrom inference.old.table rounds.old.subgoals.start stack.old
        }
        requires round { HasGoals inference.old.table rounds.old.round }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { HasGoalsFrom inference.new.table rounds.old.subgoals.start stack.new }
        ensures kept { KeepsFirst rounds.old.subgoals.start stack.old stack.new }
        ensures same { rounds.new.subgoals ≡ rounds.old.subgoals }
        ensures has { IfNeeds result (IsNextOf self.now inference.new stack.new rounds.new) }
    {
        'goals: loop {
            let Some(&goal) = rounds.round.as_slice().get(rounds.tried) else {
                match rounds.begin_round(inference, stack) {
                    Some(progress) => {
                        self.remember_goal(inference, rounds.subgoals, progress, stack.len());
                        return Outcome::Ready(progress);
                    }
                    None => continue,
                }
            };
            match self.solve_within(&rounds.subgoals.budget, inference, goal, stack) {
                Outcome::Needs(task) => return Outcome::Needs(task),
                Outcome::Ready(progress) => {
                    if !rounds.go_past(progress, stack) {
                        return Outcome::Ready(progress);
                    }
                }
            }
        }
    }

    pub(super) fn resume_rounds(
        &self,
        inference: &mut Inference,
        rounds: &mut Rounds,
        progress: Progress,
        stack: &mut Vec<Goal>,
    ) -> Solving<'a>
        requires ready { IsReady self.now inference.old }
        requires start { rounds.old.subgoals.start ≤ length stack.old }
        requires goals {
            HasGoalsFrom inference.old.table rounds.old.subgoals.start stack.old
        }
        requires round { HasGoals inference.old.table rounds.old.round }
        requires left { rounds.old.tried < length rounds.old.round }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { HasGoalsFrom inference.new.table rounds.old.subgoals.start stack.new }
        ensures kept { KeepsFirst rounds.old.subgoals.start stack.old stack.new }
        ensures same { rounds.new.subgoals ≡ rounds.old.subgoals }
        ensures has { IfNeeds result (IsNextOf self.now inference.new stack.new rounds.new) }
    {
        if rounds.go_past(progress, stack) {
            self.solve_rounds(inference, rounds, stack)
        } else {
            Outcome::Ready(progress)
        }
    }
}
