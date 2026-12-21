// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The variables that a statement reads, moves or writes, apart from the statements inside it.

ghost { from Rattle.body.specs.Ranges use HasPlace, HasPoint, HasVariable, OperandIn, RvalueIn };
ghost { from Rattle.body.specs.Reading use read };
ghost { from Rattle.derivation.specs.Handles.Mentions use AreIn, StayIn };
ghost { from RattleLemmas.Quantifiers use All };

use crate::source::{first_operand, place_in};
use body::{Callee, Operand, Place, Point, Ranged, Rvalue, Statement, Variable};

#[derive(Clone, Copy)]
pub(crate) struct Mention {
    pub(crate) variable: Variable,
    pub(crate) is_moved: bool,
}

pub(crate) fn push_mentions(function: Ranged<'_>, point: Point, mentions: &mut Vec<Mention>)
    requires { HasPoint (read function) point }
    ensures { StayIn (read function) mentions.old mentions.new }
{
    match *function.statement(point) {
        Statement::Assign(variable, value) => {
            push_value(function, value, mentions);
            push(function, variable, false, mentions);
        }
        Statement::Call(variable, callee, operands) => {
            if let Callee::Indirect(pointer) = function.callee(callee) {
                push(function, pointer, false, mentions);
            }
            push_operands(function, function.operands(operands), mentions);
            push(function, variable, false, mentions);
        }
        Statement::Write(place, value) | Statement::Replace(place, value, _) => {
            push_operand(function, value, mentions);
            push_place(function, place, mentions);
        }
        Statement::Unpack(place, _) | Statement::Drop(place, _) | Statement::Switch(place, ..) => {
            push_place(function, place, mentions);
        }
        Statement::Branch(value, ..) | Statement::Return(value) => {
            push_operand(function, value, mentions);
        }
        Statement::Await(it, _) => {
            push(function, it.destination, false, mentions);
            for variable in function.variables(it.kept) {
                push(function, *variable, false, mentions);
            }
        }
        _ => {}
    }
}

fn push_value(function: Ranged<'_>, value: Rvalue, mentions: &mut Vec<Mention>)
    requires { RvalueIn (read function) value }
    ensures { StayIn (read function) mentions.old mentions.new }
{
    match (value, place_in(value), first_operand(value)) {
        (Rvalue::Binary(_, left, right), _, _) => {
            push_operand(function, left, mentions);
            push_operand(function, right, mentions);
        }
        (Rvalue::Construct(_, fields), _, _) => {
            push_operands(function, function.operands(fields), mentions)
        }
        (_, Some(place), _) => push_place(function, place, mentions),
        (_, _, Some(operand)) => push_operand(function, operand, mentions),
        _ => {}
    }
}

fn push_operands(function: Ranged<'_>, operands: &[Operand], mentions: &mut Vec<Mention>)
    requires { All (OperandIn (read function)) operands.now }
    ensures { StayIn (read function) mentions.old mentions.new }
{
    for operand in operands {
        push_operand(function, *operand, mentions);
    }
}

#[inline]
fn push_operand(function: Ranged<'_>, operand: Operand, mentions: &mut Vec<Mention>)
    requires { OperandIn (read function) operand }
    ensures { StayIn (read function) mentions.old mentions.new }
{
    match operand {
        Operand::Copy(variable) => push(function, variable, false, mentions),
        Operand::Move(variable) => push(function, variable, true, mentions),
        Operand::Constant(..) => {}
    }
}

fn push_place(function: Ranged<'_>, place: Place, mentions: &mut Vec<Mention>)
    requires { HasPlace (read function) place }
    ensures { StayIn (read function) mentions.old mentions.new }
{
    push(function, function.places().root(place), false, mentions);
    let mut rest = place;
    while let Some((parent, step)) = function.places().split(rest) {
        if let body::Step::Element(index) = step {
            push(function, index, false, mentions);
        }
        rest = parent;
    }
}

#[inline]
fn push(_function: Ranged<'_>, variable: Variable, is_moved: bool, mentions: &mut Vec<Mention>)
    requires { HasVariable (read _function) variable }
    ensures { StayIn (read _function) mentions.old mentions.new }
{
    mentions.push(Mention { variable, is_moved });
}

/// A statement's, and then those of each statement inside it.
pub(crate) fn mentions_in(function: Ranged<'_>, outer: Point) -> Vec<Mention>
    requires { HasPoint (read function) outer }
    ensures { AreIn (read function) result }
{
    let mut mentions = Vec::new();
    for index in outer.index()..function.end_of(outer).index() {
        push_mentions(function, Point::from_index(index), &mut mentions);
    }
    mentions
}

/// Each variable that a statement or one inside it uses or sets, once.
pub fn mentioned_at(function: Ranged<'_>, outer: Point) -> Vec<Variable>
    requires { HasPoint (read function) outer }
{
    let (mentions, mut variables) = (mentions_in(function, outer), Vec::new());
    for mention in mentions.as_slice() {
        if !variables.contains(&mention.variable) {
            variables.push(mention.variable);
        }
    }
    variables
}
