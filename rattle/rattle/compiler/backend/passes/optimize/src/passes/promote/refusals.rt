// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Walks a body as the check does, but goes on after a refusal, so that one walk finds most of them.

ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir_optimizer.specs.Promote.CheckingSteps use CanCheck, CanWalk };
ghost { from Rattle.mir_optimizer.specs.Promote.Keeping use keeping };
ghost { from Rattle.mir_optimizer.specs.Promote.Plans use Has };
ghost { from Rattle.mir_optimizer.specs.Promote.Refusing use AreParts, ListsOn, listing };
ghost { from Rattle.stack.specs.Machine use lifted };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfErr, IfOk };

use super::check::{
    Around, Frame, Next, Rest, Tag, after_body, check_accesses, check_inside, ends_body, whole,
};
use super::plan::{PartId, Plan};
use super::scope::Scope;
use super::tested::lasting;
use crate::table::Table;
use crate::walk::holds_bodies;
use mir::{Body, Local};
use stack::{Machine, Step};

/// The parts whose storage has to stay in memory. `first` is one of them.
pub fn find<'b>(plan: &Plan, body: Body<'b>, first: PartId) -> Table<PartId>
    requires body { CanWalk plan.now (body_of body) }
    requires first { Has plan.now first }
    ensures { AreParts plan.now result }
{
    let mut refused = Table::new();
    refused.push(first);
    let mut finder = Finder {
        plan,
        refused,
        scope: Scope::new(),
        locals: Table::new(),
    };
    let task: Rest<'b> = whole(body, Table::new());
    let _goes_on = stack::run(&mut finder, task);
    finder.refused
}

#[derive(Drop)]
struct Finder<'a> {
    plan: &'a Plan,
    refused: Table<PartId>,
    scope: Scope,
    /// Scratch space.
    locals: Table<Local>,
}

impl<'a, 'b> Machine<Rest<'b>> for Finder<'a> {
    type Frame = Frame<'b>;

    type Value = Result<bool, PartId>;

    ghost contract = { lifted (keeping (λ it. it.plan.now) (λ it. it.refused) listing) };

    fn start(&mut self, task: Rest<'b>) -> Next<'b> {
        walk_leaves(
            self.plan,
            task,
            &mut self.refused,
            &mut self.scope,
            &mut self.locals,
        )
    }

    fn resume(&mut self, frame: Frame<'b>, value: Result<bool, PartId>) -> Next<'b> {
        let goes_on = matches!(value, Ok(true));
        after_body(self.plan, frame, goes_on, &mut self.scope)
    }
}

/// Goes as far as the first statement that holds bodies.
fn walk_leaves<'b>(
    plan: &Plan,
    mut rest: Rest<'b>,
    refused: &mut Table<PartId>,
    scope: &mut Scope,
    locals: &mut Table<Local>,
) -> Next<'b>
    requires { CanCheck plan.now rest × AreParts plan.now refused.old }
    ensures { ListsOn plan.now refused.new result }
{
    while let Some(statement) = rest.body.next() {
        let checked = check_accesses(plan, &statement, scope, &rest.known, locals);
        let tag = noting(plan, checked, refused);
        if ends_body(&statement) {
            return Step::Done(Ok(false));
        }
        if holds_bodies(&statement) {
            let around = Around {
                statement,
                tag,
                known: rest.known,
                later: rest.body,
            };
            return check_inside(plan, around, rest.previous, scope);
        }
        rest.known = lasting(plan, &rest.known, None, &statement);
        rest.previous = tag;
    }
    Step::Done(Ok(true))
}

fn noting(
    plan: &Plan,
    checked: Result<Option<Tag>, PartId>,
    refused: &mut Table<PartId>,
) -> Option<Tag>
    requires tag { IfOk checked λ it. IfSome it λ tag. Has plan.now tag.part }
    requires part { IfErr checked (Has plan.now) × AreParts plan.now refused.old }
    ensures tag { IfSome result λ tag. Has plan.now tag.part }
    ensures parts { AreParts plan.now refused.new }
{
    match checked {
        Ok(tag) => tag,
        Err(part) => {
            refused.push(part);
            None
        }
    }
}
