// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop goes by its label, or else by the variable that its first exit tests.

ghost { from Rattle.body.specs.Ranges use HasPoint, HasVariable, OperandIn, RvalueIn, StatementIn };
ghost { from Rattle.derivation.specs.Handles.Names use AreFlows };
ghost { from Rattle.derivation.specs.Handles.Reader use body_in };
ghost { from RattleLemmas.Options use IfSome };

use crate::names::joined;
use crate::names::subjects::{Subjects, or};
use crate::operators::left_operand;
use crate::source::{Reader, first_operand, place_in};
use body::{Operand, Point, Rvalue, Statement, Variable};

impl Subjects {
    pub(crate) fn loop_name(&self, source: &Reader<'_>, point: Point) -> String
        requires fits { AreFlows (body_in source.now) self.now.flows }
        requires point { HasPoint (body_in source.now) point }
    {
        if let Some(label) = source.label_at(point) {
            // Its state is declared beside the function's `given`.
            let first = if label == "given" { "loop" } else { "" };
            return joined(first, label);
        }

        // A `for` tests a hidden iterator, and its site has its pattern's first name.
        let block = Point::from_index(point.index().saturating_sub(1));
        let tested = match first_exit_test(source, point) {
            Some(test) if source.site_name(block) != "for" => self.tested_variable(source, test),
            _ => "",
        };
        joined(
            "loop",
            or(
                or(tested, source.site_name(point)),
                self.first_variable(source, point),
            ),
        )
    }

    /// Follows temporaries back by their first operands, so `queue.pop()` tests `queue`.
    fn tested_variable<'a>(&self, source: &Reader<'a>, test: Point) -> &'a str
        requires fits { AreFlows (body_in source.now) self.now.flows }
        requires test { HasPoint (body_in source.now) test }
    {
        let mut next = first_input(source, *source.function().statement(test));
        while let Some(variable) = next {
            match self.definition(source, variable) {
                Some(Statement::Scope(..)) => next = self.operator_input(source, variable),
                Some(statement) => next = first_input(source, statement),
                None => return source.name_of(variable),
            }
        }
        ""
    }

    /// The first input of the checked operator that sets a temporary.
    fn operator_input(&self, source: &Reader<'_>, variable: Variable) -> Option<Variable>
        requires fits { AreFlows (body_in source.now) self.now.flows }
        requires variable { HasVariable (body_in source.now) variable }
        ensures { IfSome result (HasVariable (body_in source.now)) }
    {
        let operator = self.set_at(source, variable)?;
        variable_of(source, left_operand(source.function(), operator)?)
    }
}

/// The first test in the first of a loop's own statements that can leave it, other than by `?`.
fn first_exit_test(source: &Reader<'_>, its_loop: Point) -> Option<Point>
    requires { HasPoint (body_in source.now) its_loop }
    ensures { IfSome result (HasPoint (body_in source.now)) }
{
    let function = source.function();
    let (mut index, end) = (its_loop.index() + 1, function.end_of(its_loop).index());
    let (mut statement_end, mut test, mut target_ends) = (index, None, Vec::new());

    while index < end {
        let point = Point::from_index(index);
        let (statement, after) = (*function.statement(point), function.end_of(point).index());
        while matches!(target_ends.last(), Some(last) if *last <= index) {
            target_ends.pop();
        }
        if index >= statement_end && !matches!(statement, Statement::Scope(..)) {
            statement_end = after;
            test = None;
        }

        index += 1;
        match *function.statement(point) {
            Statement::Switch(..) if source.site_name(point) == "?" => index = after,
            Statement::Branch(..) if source.is_inside_operator(point) => {}
            Statement::Branch(..) | Statement::Switch(..) => test = test.or(Some(point)),
            Statement::Block(_) | Statement::Loop(_) => target_ends.push(after),
            Statement::Exit(depth) if depth as usize > target_ends.len() => return test,
            Statement::Return(_) => return test,
            _ => {}
        }
    }
    None
}

fn first_input(source: &Reader<'_>, statement: Statement) -> Option<Variable>
    requires { StatementIn (body_in source.now) statement }
    ensures { IfSome result (HasVariable (body_in source.now)) }
{
    let function = source.function();
    match statement {
        Statement::Assign(_, value) => variable_in(source, value),
        Statement::Switch(place, ..) => Some(function.places().root(place)),
        Statement::Branch(operand, ..) | Statement::Write(_, operand) => variable_of(
            source, operand,
        ),
        Statement::Call(_, _, operands) => variable_of(
            source,
            *function.operands(operands).first()?,
        ),
        _ => None,
    }
}

pub(crate) fn variable_in(source: &Reader<'_>, value: Rvalue) -> Option<Variable>
    requires { RvalueIn (body_in source.now) value }
    ensures { IfSome result (HasVariable (body_in source.now)) }
{
    match place_in(value) {
        Some(place) => Some(source.function().places().root(place)),
        None => variable_of(source, first_operand(value)?),
    }
}

fn variable_of(_source: &Reader<'_>, operand: Operand) -> Option<Variable>
    requires { OperandIn (body_in _source.now) operand }
    ensures { IfSome result (HasVariable (body_in _source.now)) }
{
    match operand {
        Operand::Copy(variable) | Operand::Move(variable) => Some(variable),
        Operand::Constant(..) => None,
    }
}
