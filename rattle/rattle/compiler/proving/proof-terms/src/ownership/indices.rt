// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each test and each binding of a pattern has an index variable of its own. So places that differ only
//! in variables that hold the same literal, or the slice's length less the same literal, are one place.

use crate::handles::{Function, Operand, Place, Places, Rvalue, Statement, Step, Variable};
use crate::ownership::checked::measured_by;
use body::BinaryOp;

#[derive(Clone, Copy, PartialEq, Eq)]
#[total]
enum Holds {
    Nothing,
    Literal(u64),
    Length,
    LengthLess(u64),
    Anything,
}

#[derive(Drop)]
pub(crate) struct Indices<'a> {
    places: Places<'a>,
    /// One for each variable.
    holds: Vec<Holds>,
}

impl<'a> Indices<'a> {
    pub(crate) fn of(function: Function<'a>) -> Self {
        let places = function.places();
        let mut indices = Indices {
            places,
            holds: Vec::new(),
        };
        for index in 0..function.variable_count() {
            indices.holds.push(if index < function.parameter_count() {
                Holds::Anything
            } else {
                Holds::Nothing
            });
        }
        for point in function.body().points() {
            match function.statement(point) {
                Statement::Assign(variable, Rvalue::Operand(Operand::Constant(_, bits))) => {
                    indices.note(variable, Holds::Literal(bits))
                }
                Statement::Assign(variable, Rvalue::Read(place))
                    if measured_by(function, place).is_some() => {
                    indices.note(variable, Holds::Length)
                }
                Statement::Assign(
                    variable,
                    Rvalue::Binary(BinaryOp::Sub, length, Operand::Constant(_, bits)),
                ) if indices.is_length(length) => indices.note(variable, Holds::LengthLess(bits)),
                Statement::Assign(variable, _) | Statement::Call(variable, ..) => {
                    indices.note(variable, Holds::Anything)
                }
                Statement::Write(place, _) => indices.note(places.root(place), Holds::Anything),
                Statement::Await(it, _) => indices.note(it.destination, Holds::Anything),
                _ => {}
            }
        }
        indices
    }

    fn note(&mut self, variable: Variable<'a>, value: Holds) {
        if let Some(it) = self.holds.get_mut(variable.index() as usize) {
            *it = if *it == Holds::Nothing {
                value
            } else {
                Holds::Anything
            };
        }
    }

    /// The only value that it ever has.
    pub(crate) fn literal(&self, index: Variable<'a>) -> Option<u64> {
        match self.holds.get(index.index() as usize)? {
            Holds::Literal(bits) => Some(*bits),
            _ => None,
        }
    }

    fn is_length(&self, operand: Operand<'a>) -> bool {
        let (Operand::Copy(it) | Operand::Move(it)) = operand else {
            return false;
        };
        matches!(self.holds.get(it.index() as usize), Some(Holds::Length))
    }

    /// What it holds, if it always picks the same element.
    fn fixed(&self, index: Variable<'a>) -> Option<Holds> {
        let holds = *self.holds.get(index.index() as usize)?;
        matches!(holds, Holds::Literal(_) | Holds::LengthLess(_)).then_some(holds)
    }

    fn is_same_step(&self, one: Step<'a>, other: Step<'a>) -> bool {
        if let (Step::Element(first), Step::Element(second)) = (one, other)
            && let (Some(left), Some(right)) = (self.fixed(first), self.fixed(second))
        {
            return left == right;
        }
        one == other
    }

    pub(crate) fn is_same(&self, mut one: Place<'a>, mut other: Place<'a>) -> bool {
        while one != other {
            let (Some(own), Some(theirs)) = (self.places.split(one), self.places.split(other))
            else {
                return false;
            };
            if !self.is_same_step(own.1, theirs.1) {
                return false;
            }
            (one, other) = (own.0, theirs.0);
        }
        true
    }

    pub(crate) fn contains(&self, outer: Place<'a>, mut inner: Place<'a>) -> bool {
        while !self.is_same(outer, inner) {
            let Some((parent, _)) = self.places.split(inner) else {
                return false;
            };
            inner = parent;
        }
        true
    }

    pub(crate) fn is_in_one_of(&self, wholes: &[Place<'a>], place: Place<'a>) -> bool {
        for whole in wholes {
            if self.contains(*whole, place) {
                return true;
            }
        }
        false
    }

    /// Whether a change to `changed` can make this another element's place.
    pub(crate) fn depends_on(&self, mut place: Place<'a>, changed: Place<'a>) -> bool {
        while let Some((parent, step)) = self.places.split(place) {
            if let Step::Element(index) = step
                && self.places.of(index) == changed
                && self.fixed(index).is_none()
            {
                return true;
            }
            place = parent;
        }
        false
    }
}
