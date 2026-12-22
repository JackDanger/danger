// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes once what the arms of a switch end in.
//!
//! A coroutine's `drop` has an arm for each `await`, which drops all that is in scope there.

ghost { from Rattle.mir.specs.Bodies use Body as Packed, arms_with, body_of };
ghost { from Rattle.mir.specs.Meaning use operand_of };
ghost { from Rattle.resume.specs.Running use RunAlike };
ghost { from Rattle.resume.specs.Tails use Grows, IsSound, Leads, Runs, rewound, rewound_arms };
ghost { from RattleDenotation.Expressions use Locals };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome };

use crate::labels::switch;
use crate::pieces::{END, Pending, Pieces, Target};
use mir::{Arm, Body, BodyBuf, List, Operand, Statement};
use stack::Stack;

pub(crate) fn share_tails<'a>(
    test: Operand,
    arms: List<'a, Arm<'a>>,
    last: Body<'a>,
) -> Option<BodyBuf>
    ensures {
        IfSome result λ it. (locals : Locals)
          → RunAlike locals (body_of it) (Syntax.◌⨾◌ (Syntax.switch (operand_of test) (arms_with body_of arms last)) Syntax.skip)
    }
{
    let mut it = Sharer {
        pieces: Pieces::new(),
        links: Vec::new(),
    };
    let (mut left, mut starts) = (arms_backward(arms), Stack::new());
    let otherwise = add_arm(&mut it, last)?;
    while let Some(arm) = left.pop() {
        let Arm { keys, body } = arm;
        starts.push((keys, Pending::at(add_arm(&mut it, body)?)));
    }

    let Sharer { pieces, .. } = it;
    let whole = switch(&pieces, test, starts, Pending::at(otherwise))?;
    let start = pieces.placed(whole)?;
    Some(pieces.after(start))
}

#[derive(Drop)]
struct Sharer {
    pieces: Pieces,
    /// Those of the latest arm, from its end.
    links: Vec<Link>,
}

/// The piece `target` runs the code and then `next`.
#[derive(Drop)]
struct Link {
    target: Target,
    code: BodyBuf,
    next: Target,
}

fn add_arm(it: &mut Sharer, body: Body<'_>) -> Option<Target>
    requires { IsSound it.old }
    ensures { IfSome result λ start. Grows it.old it.new × Runs it.new.pieces start (body_of body) }
{
    let (mut left, mut start, mut position) = (steps_backward(body), END, 0usize);
    while let Some(code) = left.pop() {
        start = add_step(it, position, code, start)?;
        position = position.saturating_add(1);
    }
    Some(start)
}

/// `position` counts from the arm's end.
fn add_step(it: &mut Sharer, position: usize, code: BodyBuf, next: Target) -> Option<Target>
    requires { IsSound it.old × (next ≤ length it.old.pieces) }
    ensures {
        IfSome result λ start. Grows it.old it.new × Leads it.new.pieces start (body_of code) next
    }
{
    if let Some(target) = find_link(it, position, &code, next) {
        return Some(target);
    }
    add_link(it, position, code, next)
}

fn find_link(it: &Sharer, position: usize, code: &BodyBuf, next: Target) -> Option<Target>
    requires { IsSound it.now }
    ensures { IfSome result λ start. Leads it.now.pieces start (body_of code.now) next }
{
    if position >= it.links.len() {
        return None;
    }
    let link = &it.links[position];
    if link.next != next {
        return None;
    }
    if !link.code.as_body().is_same(&code.as_body()) {
        return None;
    }
    Some(link.target)
}

fn add_link(it: &mut Sharer, position: usize, code: BodyBuf, next: Target) -> Option<Target>
    requires { IsSound it.old × (next ≤ length it.old.pieces) }
    ensures { IfSome result λ start. Grows it.old it.new × Leads it.new.pieces start (body_of code) next }
{
    let piece = it
        .pieces
        .with_plain(code.as_body(), &[], Pending::at(next))?;
    let target = it.pieces.add(piece)?;
    it.links.truncate(position);
    it.links.push(Link { target, code, next });
    Some(target)
}

/// A step ends at each statement that isn't an assignment, so it has a call with its arguments.
fn steps_backward(mut body: Body<'_>) -> Stack<BodyBuf>
    ensures { rewound result Syntax.skip ≡ body_of body }
{
    let (mut all, mut step) = (Stack::new(), BodyBuf::new());
    while let Some(statement) = body.next() {
        step.push(&statement);
        if !is_assignment(&statement) {
            all.push(step);
            step = BodyBuf::new();
        }
    }
    all.push(step);
    all
}

#[total]
fn is_assignment(statement: &Statement<'_>) -> bool {
    matches!(statement, Statement::Assign(..))
}

fn arms_backward<'a>(mut arms: List<'a, Arm<'a>>) -> Stack<Arm<'a>>
    ensures { (last : Packed) → rewound_arms result (Syntax.otherwise (body_of last)) ≡ arms_with body_of arms last }
{
    let mut all = Stack::new();
    while let Some(arm) = arms.next() {
        all.push(arm);
    }
    all
}
