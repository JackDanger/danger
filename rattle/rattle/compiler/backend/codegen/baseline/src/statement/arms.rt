// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The arms of a switch, with the labels at which their bodies start.

ghost { from Rattle.assembler.specs.Assembler use Nothing };
ghost {
  from Rattle.x64_backend.specs.Statements.Cases use LabeledArms, OpensAll, TakesArm, cases_of
};
ghost { from Rattle.x64_backend.specs.Emits use Writes };
ghost { from Rattle.x64_refinement.specs.Internal.Statement.Cases use with_label };
ghost { from std.List use reverse };

use crate::codegen::Codegen;
use crate::statement::cases::Case;
use assembler::{Label, Unbound};
use mir::{Arm, Element, List};
use std::marker::Model;

#[derive(Drop)]
pub struct Arms<'b> {
    arms: List<'b, Arm<'b>>,
    /// The first arm's is last.
    labels: Vec<Unbound>,
    ghost invariant: {
        length labels ≡ length arms
    },
}

impl<'b> Model for Arms<'b> {
    ghost Value = { LabeledArms };

    ghost Arms = {
        λ arms labels. (arms, reverse labels)
    };
}

impl<'b> Arms<'b> {
    pub fn new(pass: &mut Codegen<'_>, arms: List<'b, Arm<'b>>) -> Arms<'b>
        ensures arms { result.0 ≡ arms }
        ensures writes { Writes pass.old pass.new Nothing }
        ensures labels { OpensAll pass.old.asm pass.new.asm result.1 }
    {
        let count = arms.len();
        let mut labels = Vec::with_capacity(count);
        for made in 0..count {
            labels.push(pass.fresh_label());
        }
        Arms { arms, labels }
    }

    /// Each key, with its arm's label.
    pub fn cases(&self) -> Vec<Case>
        ensures { result ≡ cases_of self.now.0 self.now.1 }
    {
        cases_of(self.arms.copy(), &self.labels)
    }

    pub fn next(&mut self) -> Option<(Arm<'b>, Unbound)>
        ensures { TakesArm self.old result self.new }
    {
        let arm = self.arms.next()?;
        let label = self.labels.pop().unwrap();
        Some((arm, label))
    }
}

fn cases_of<'b>(mut arms: List<'b, Arm<'b>>, labels: &[Unbound]) -> Vec<Case>
    requires { length labels.now ≡ length arms }
    ensures { result ≡ cases_of arms (reverse labels.now) }
{
    let mut cases = Vec::with_capacity(labels.len());
    let mut left = labels.len();

    while let Some(arm) = arms.next() {
        left -= 1;
        push_keys(&mut cases, arm.keys, labels[left].label());
    }
    cases
}

fn push_keys(cases: &mut Vec<Case>, mut keys: List<'_, u128>, label: Label)
    ensures { cases.new ≡ cases.old ++ with_label keys label }
{
    while let Some(key) = keys.next() {
        cases.push((key, label));
    }
}
