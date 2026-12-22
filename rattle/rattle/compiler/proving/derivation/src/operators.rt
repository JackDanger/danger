// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A checked operator is a scope that has its method's name, such as `add`. Rules and names take it as
//! one call, and don't look inside.

ghost { from Rattle.body.specs.Ranges use HasPoint, HasVariable, OperandIn };
ghost { from Rattle.body.specs.Reading use read };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::mentions::{Mention, mentions_in};
use crate::set::Set;
use body::{Operand, Point, Ranged, Rvalue, Statement, Variable};

/// Its one step is a `Rule::Call`, at this point.
pub fn is_checked_operator(function: Ranged<'_>, point: Point) -> bool
    requires { HasPoint (read function) point }
{
    matches!(*function.statement(point), Statement::Scope(..)) && function.site(point).has_name()
}

pub(crate) fn points_inside_operators(function: Ranged<'_>) -> Set<Point> {
    let (mut inside, mut end) = (Set::new(), 0);
    for index in 0..function.on_cancel().end().index() {
        let point = Point::from_index(index);
        if index < end {
            inside.insert(point);
        } else if is_checked_operator(function, point) {
            end = function.end_of(point).index();
        }
    }
    inside
}

/// Of the statement that sets its result.
pub(crate) fn last_point(function: Ranged<'_>, operator: Point) -> Point
    requires { HasPoint (read function) operator }
    ensures { HasPoint (read function) result }
{
    Point::from_index(function.end_of(operator).index() - 1)
}

pub(crate) fn result_of(function: Ranged<'_>, operator: Point) -> Option<Variable>
    requires { HasPoint (read function) operator }
    ensures { IfSome result (HasVariable (read function)) }
{
    match *function.statement(last_point(function, operator)) {
        Statement::Assign(variable, _) => Some(variable),
        Statement::Call(variable, ..) => Some(variable),
        _ => None,
    }
}

/// Each use of a variable from outside it, in order.
pub(crate) fn uses_of(function: Ranged<'_>, operator: Point, own: &[Variable]) -> Vec<Operand>
    requires { HasPoint (read function) operator }
    ensures { All (OperandIn (read function)) result }
{
    let (mentions, mut uses) = (mentions_in(function, operator), Vec::new());

    // The last mention is of the result.
    for position in 1..mentions.len() {
        let mention = mentions[position - 1];
        if !own.contains(&mention.variable) {
            uses.push(as_operand(function, mention));
        }
    }
    uses
}

fn as_operand(_function: Ranged<'_>, mention: Mention) -> Operand
    requires { HasVariable (read _function) mention.variable }
    ensures { OperandIn (read _function) result }
{
    if mention.is_moved {
        Operand::Move(mention.variable)
    } else {
        Operand::Copy(mention.variable)
    }
}

/// The last statement takes it if that is the plain operator, and otherwise the first does.
pub(crate) fn left_operand(function: Ranged<'_>, operator: Point) -> Option<Operand>
    requires { HasPoint (read function) operator }
    ensures { IfSome result (OperandIn (read function)) }
{
    let last = last_point(function, operator);
    if let Statement::Assign(_, Rvalue::Binary(_, left, _)) = *function.statement(last) {
        return Some(left);
    }
    if operator.index() >= last.index() {
        return None;
    }
    match *function.statement(Point::from_index(operator.index() + 1)) {
        Statement::Call(_, _, operands) => Some(*function.operands(operands).first()?),
        _ => None,
    }
}
