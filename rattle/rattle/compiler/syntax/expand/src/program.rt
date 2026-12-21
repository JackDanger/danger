// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The small program that a rule's matcher compiles to.

ghost { from Rattle.expansion.specs.Steps use IsClosed, target };
ghost { from RattleLemmas.Options use IfSome };

use crate::rules::{Repetition, Variable};
use crate::token::{Group, Tokens};
use syntax::Fragment;
use syntax::TokenKind::{Or, Plus, Question};

#[derive(Clone, Copy)]
pub(crate) enum Step {
    /// Takes a token like the one at this index.
    Token(usize),
    Variable(Variable),
    /// Goes on both here and at another step.
    Fork(usize),
    Jump(usize),
    /// These start a repetition, and each of its iterations.
    Enter(Group),
    Iterate(Group),
}

#[derive(Drop)]
pub(crate) struct Program {
    steps: Vec<Step>,
    ghost is_closed: { IsClosed steps },
}

impl Program {
    pub(crate) fn new() -> Self {
        Program { steps: Vec::new() }
    }

    pub(crate) fn start(&self) -> Place<'_> {
        Place {
            program: self,
            index: 0,
        }
    }

    pub(crate) fn push(&mut self, step: Step)
        requires { target step ≤ length self.old.steps + 1 }
        ensures { length self.new.steps ≡ length self.old.steps + 1 }
    {
        self.steps.push(step);
    }

    /// Starts a repetition, and gives the index of the step that may skip it.
    pub(crate) fn open(&mut self, group: Group) -> usize
        ensures { (length self.old.steps ≤ result) × (result < length self.new.steps) }
    {
        self.push(Step::Enter(group));
        let entry = self.reserve();
        self.push(Step::Iterate(group));
        entry
    }

    /// Ends the repetition for which `open` gave `entry`.
    pub(crate) fn close(&mut self, entry: usize, repetition: Repetition<'_>)
        requires { entry < length self.old.steps }
        ensures { length self.old.steps ≤ length self.new.steps }
    {
        if repetition.operator != Question {
            let exit = self.reserve();
            if let Some((separator, _)) = repetition.separator {
                self.push(Step::Token(separator));
            }
            self.push(Step::Jump(entry + 1));
            self.fork_to_end(exit);
        }
        if repetition.operator != Plus {
            self.fork_to_end(entry);
        }
    }

    /// Whether a `|` may come right after a `pat`, other than by starting the next iteration.
    pub(crate) fn has_bar_after_pattern(&self, tokens: &Tokens) -> bool {
        let (mut follows_pattern, mut skipped_to) = (false, Vec::new());
        for (index, &step) in self.steps.iter().enumerate() {
            follows_pattern |= skipped_to.contains(&index);
            match step {
                Step::Token(wanted) if follows_pattern && tokens.is(wanted, Or) => return true,
                Step::Token(_) => follows_pattern = false,
                Step::Variable(variable) => follows_pattern = variable.fragment == Fragment::Pat,
                Step::Fork(to) if follows_pattern => skipped_to.push(to),
                _ => {}
            }
        }
        false
    }

    /// Adds a step that does nothing yet, and gives its index.
    fn reserve(&mut self) -> usize
        ensures index { result ≡ length self.old.steps }
        ensures len { length self.new.steps ≡ result + 1 }
    {
        let index = self.steps.len();
        self.push(Step::Jump(index + 1));
        index
    }

    fn fork_to_end(&mut self, index: usize)
        requires { index < length self.old.steps }
        ensures { length self.new.steps ≡ length self.old.steps }
    {
        let end = self.steps.len();
        self.steps[index] = Step::Fork(end);
    }
}

/// One of a program's steps, or its end.
#[derive(Clone, Copy)]
pub(crate) struct Place<'a> {
    program: &'a Program,
    index: usize,
    ghost in_range: { index ≤ length program.now.steps },
}

impl<'a> Place<'a> {
    /// The step here, and the place after it.
    pub(crate) fn step(self) -> Option<(Step, Place<'a>)>
        ensures {
            IfSome result (λ (step, next). target step ≤ length next.program.now.steps)
        }
    {
        if self.index == self.program.steps.len() {
            return None;
        }
        Some((self.program.steps[self.index], self.jump(self.index + 1)))
    }

    pub(crate) fn jump(self, index: usize) -> Place<'a>
        requires { index ≤ length self.program.now.steps }
        ensures { result.program.now ≡ self.program.now }
    {
        Place {
            program: self.program,
            index,
        }
    }
}
