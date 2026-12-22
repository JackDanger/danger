// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The variables that a `for` loop keeps between its turns. The code can't name them, but goals do.

use crate::handles::{Body, Function, Operand, Rvalue, Statement, Variable};
use types::Access;

/// Each of those with its name, such as `x-iterator`. A counter is mostly declared with its pattern's.
pub(crate) fn unnamed_variables<'a>(function: Function<'a>) -> Vec<(Variable<'a>, String)> {
    let (mut found, mut is_after_for) = (Vec::new(), false);
    for point in function.body().points() {
        let name = function.name(function.site(point));
        if is_after_for
            && let Statement::Loop(turn) = function.statement(point)
        {
            name_kept(
                function,
                turn,
                name.strip_prefix("'").unwrap_or(name),
                &mut found,
            );
        }
        is_after_for = name == "for";
    }
    found
}

fn name_kept<'a>(
    function: Function<'a>,
    turn: Body<'a>,
    subject: &str,
    found: &mut Vec<(Variable<'a>, String)>,
) {
    if let Some(iterator) = first_borrowed(function, turn) {
        let dash = if subject.is_empty() { "" } else { "-" };
        found.push((iterator, format!("{subject}{dash}iterator")));
    } else if let Some((counter, end)) = counted(function, turn) {
        let subject = if subject.is_empty() { "for" } else { subject };
        found.push((end, format!("{subject}-end")));
        if function.name(function.declaration(counter).site).is_empty() {
            found.push((counter, format!("{subject}-counter")));
        }
    }
}

/// The iterator. A loop over a range of integers starts with a test instead.
pub(crate) fn first_borrowed<'a>(function: Function<'a>, turn: Body<'a>) -> Option<Variable<'a>> {
    for point in turn.points() {
        match function.statement(point) {
            Statement::Assign(_, Rvalue::Borrow(Access::Unique, place)) => {
                return Some(function.places().root(place));
            }
            Statement::Scope(..) | Statement::Note(_) => {}
            _ => return None,
        }
    }
    None
}

/// The counter and the end, which that test compares.
pub(crate) fn counted<'a>(
    function: Function<'a>,
    turn: Body<'a>,
) -> Option<(Variable<'a>, Variable<'a>)> {
    let mut read = Vec::new();
    for point in turn.points() {
        let operands = match function.statement(point) {
            Statement::Assign(_, Rvalue::Operand(it)) => vec![it],
            Statement::Assign(_, Rvalue::Binary(_, left, right)) => vec![left, right],
            Statement::Call(_, _, operands) => function.operands(operands),
            Statement::Scope(..) | Statement::Note(_) => continue,
            _ => break,
        };
        for operand in &operands {
            if let Operand::Copy(variable) = *operand {
                read.push(variable);
            }
        }
    }
    let end = read.pop()?;
    Some((read.pop()?, end))
}
