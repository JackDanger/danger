// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The steps that would conflict with a loan. A loan that stays alive for long usually has few, and
//! if it is alive at none that it can reach, its search can stop.

ghost { from Rattle.borrowck.specs.Ids.Body use AreOf, body_of };
ghost { from Rattle.borrowck.specs.Ids.Facts use HasLabel, IsLoan };

use crate::context::Context;
use crate::facts::Facts;
use crate::facts::graph::Control;
use crate::ids::{LabelId, LocalId, StepId};
use crate::loans::{Loan, conflict_at, is_ended};
use std::collections::HashMap;

#[derive(Drop)]
pub struct Threats {
    /// Whether the next two are this body's.
    is_outlined: bool,
    /// The steps that end locals, in order, each with the outermost of those.
    exits: Vec<(StepId, LocalId)>,
    /// The first and the last step of each outermost loop, in order.
    loops: Vec<(StepId, StepId)>,
    /// Loans of one kind on one place have the same.
    listed: HashMap<u64, Vec<StepId>>,
}

impl Threats {
    pub fn new() -> Self {
        Threats {
            is_outlined: false,
            exits: Vec::new(),
            loops: Vec::new(),
            listed: HashMap::new(),
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        if self.is_outlined {
            self.is_outlined = false;
            self.exits.clear();
            self.loops.clear();
            self.listed.clear();
        }
    }

    /// Lists the loan's, unless that takes more than `most` looks.
    pub fn list(&mut self, context: &Context<'_>, facts: &Facts, loan: Loan, most: usize)
        requires body { AreOf (body_of context.now) facts.now }
        requires loan { IsLoan facts.now loan }
    {
        if !self.is_outlined {
            self.outline(facts);
        }
        if self.of(loan).is_none()
            && let Some(mut steps) = among_accesses(context, facts, loan, most)
            && self.add_exits(facts, loan, most, &mut steps)
        {
            self.listed.insert(key_of(loan), steps);
        }
    }

    pub fn of(&self, loan: Loan) -> Option<&Vec<StepId>> {
        self.listed.get(&key_of(loan))
    }

    /// The index of the earliest step that may come after this one. Only a loop jumps backward.
    pub fn earliest_after(&self, step: StepId) -> u32 {
        let around = self.loops.partition_point(|it| it.1 < step);
        match self.loops.get(around) {
            Some(&(head, _)) if head <= step => head.index(),
            _ => step.index().saturating_add(1),
        }
    }

    fn outline(&mut self, facts: &Facts) {
        self.is_outlined = true;
        let mut steps = facts.steps();
        while let Some(step) = steps.pop_front() {
            match facts.step(step).control {
                Control::Leave { outermost } => self.exits.push((step, outermost)),
                Control::Label(label) => self.add_loop(facts, label, step),
                _ => {}
            }
        }
    }

    /// If the label is the head of one.
    fn add_loop(&mut self, facts: &Facts, label: LabelId, head: StepId)
        requires { HasLabel facts.now label }
    {
        let Some(jump) = facts.label(label).last_jump else {
            return;
        };
        let last = facts.jump(jump).from;
        match self.loops.last_mut() {
            Some(outer) if head <= outer.1 => outer.1 = outer.1.max(last),
            _ if head <= last => self.loops.push((head, last)),
            _ => {}
        }
    }

    /// Control leaves the lender's scope only by a step that ends it, so no other step counts.
    fn add_exits(&self, facts: &Facts, loan: Loan, most: usize, steps: &mut Vec<StepId>) -> bool
        requires { IsLoan facts.now loan }
    {
        let scope = facts.local(loan.local).scope;
        let first = self.exits.partition_point(|it| it.0 < scope.start());
        for (looks, &(step, outermost)) in self.exits.iter().skip(first).enumerate() {
            if step >= scope.end() {
                return true;
            } else if looks >= most {
                return false;
            } else if is_ended(facts, loan, outermost) {
                steps.push(step);
            }
        }
        true
    }
}

fn key_of(loan: Loan) -> u64 {
    loan.place.index() as u64 * 4 + loan.kind as u64
}

fn among_accesses(
    context: &Context<'_>,
    facts: &Facts,
    loan: Loan,
    most: usize,
) -> Option<Vec<StepId>>
    requires body { AreOf (body_of context.now) facts.now }
    requires loan { IsLoan facts.now loan }
{
    let (mut steps, mut left) = (Vec::new(), most);
    let mut next = facts.local(loan.local).last_access;
    while let Some(id) = next {
        left = left.checked_sub(1)?;
        let access = facts.access(id);
        if conflict_at(context, facts, loan, facts.step(access.step)).is_some() {
            steps.push(access.step);
        }
        next = access.earlier;
    }
    Some(steps)
}
