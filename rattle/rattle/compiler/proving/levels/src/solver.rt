// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Solves equations between levels.

use crate::Error;
use crate::order::Order;
use base::{Name, Span, checked};
use statements::{Level, LevelVariable};

#[derive(Drop)]
struct Equation {
    one: Level,
    other: Level,
    origin: Origin,
}

#[derive(Clone, Drop)]
pub(crate) struct Origin {
    pub(crate) span: Span,
    /// The item and the trait, if the second level is what a bound wants.
    pub(crate) bound: Option<(Name, Name)>,
}

impl Origin {
    /// The error for two levels that are not equal here.
    fn differ(self, one: Level, other: Level) -> (Span, Error) {
        let Origin { span, bound } = self;
        match bound {
            Some((item, of)) => (span, Error::BoundDiffers(item, of, other, one)),
            None => (span, Error::Differ(one, other)),
        }
    }
}

#[derive(Drop)]
pub(crate) struct Solver {
    order: Order,
    /// Each unknown's value, which may have other unknowns but never leads back to it.
    values: Vec<Option<Level>>,
    /// Those that decide no unknown yet.
    waiting: Vec<Equation>,
    /// What some levels are, if no equation decides them.
    preferred: Vec<(Level, Level)>,
    pub(crate) errors: Vec<(Span, Error)>,
}

impl Solver {
    /// It starts with this many unknowns.
    pub(crate) fn new(order: Order, unknowns: u32) -> Self {
        let mut solver = Solver {
            order,
            values: Vec::new(),
            waiting: Vec::new(),
            preferred: Vec::new(),
            errors: Vec::new(),
        };
        for _ in 0..unknowns {
            solver.values.push(None);
        }
        solver
    }

    pub(crate) fn order(&self) -> &Order {
        &self.order
    }

    pub(crate) fn unknown(&mut self) -> Level {
        let number = checked::to_u32(self.values.len());
        self.values.push(None);
        Level::variable(LevelVariable::Unknown(number))
    }

    pub(crate) fn prefer(&mut self, level: &Level, value: &Level) {
        self.preferred.push((level.clone(), value.clone()));
    }

    /// A header's witness that nothing has fitted says nothing.
    pub(crate) fn equate(&mut self, one: &Level, other: &Level, origin: Origin) {
        if one == other || !one.is_fitted() || !other.is_fitted() {
            return;
        }

        let (one, other) = (self.resolved(one), self.resolved(other));
        if one == other || self.decide(&one, &other) || self.decide(&other, &one) {
            return;
        }
        if has_unknown(&one) || has_unknown(&other) {
            self.waiting.push(Equation { one, other, origin });
        } else if !self.order.are_equal(&one, &other) {
            self.errors.push(origin.differ(one, other));
        }
    }

    /// Solves `?a + n = other`, if that has one solution. Of two unknowns, the later one gets a value.
    fn decide(&mut self, one: &Level, other: &Level) -> bool {
        let Some((LevelVariable::Unknown(number), added)) = one.only_term() else {
            return false;
        };
        if let Some((LevelVariable::Unknown(later), more)) = other.only_term()
            && number < later
            && added == more
        {
            return false;
        }
        if other.mentions(LevelVariable::Unknown(number)) {
            return false;
        }

        let Some(value) = self.order.simplified(other).minus(added) else {
            return false;
        };
        self.set(number, value);
        true
    }

    fn set(&mut self, number: u32, value: Level) {
        if let Some(slot) = self.values.get_mut(number as usize) {
            *slot = Some(value);
        }
    }

    /// Whether the equations so far make them equal.
    pub(crate) fn are_same(&self, these: &[Level], those: &[Level]) -> bool {
        these.len() == those.len()
            && these.iter().zip(those.iter()).all(|(one, other)| one == other
                || self.resolved(one) == self.resolved(other))
    }

    fn resolved(&self, level: &Level) -> Level {
        let (mut found, mut pending) = (Level::number(level.constant()), level.terms().to_vec());
        while let Some((variable, added)) = pending.pop() {
            if let LevelVariable::Unknown(number) = variable
                && let Some(Some(value)) = self.values.get(number as usize)
            {
                found = found.max(&Level::number(value.constant()).plus(added));
                for &(inner, more) in value.terms() {
                    pending.push((inner, more.saturating_add(added)));
                }
            } else {
                found = found.max(&Level::variable(variable).plus(added));
            }
        }
        found
    }

    /// Gives each unknown a value. One that nothing decides is the logic's level.
    pub(crate) fn finish(&mut self) {
        self.retry();
        for (level, value) in std::mem::take(&mut self.preferred) {
            let (level, value) = (self.resolved(&level), self.resolved(&value));
            if self.decide(&level, &value) {
                self.retry();
            }
        }
        for number in 0..checked::to_u32(self.values.len()) {
            if matches!(self.values.get(number as usize), Some(None)) {
                self.set(number, Level::logic());
                self.retry();
            }
        }
    }

    /// Each round that goes on has fewer equations.
    fn retry(&mut self) {
        loop {
            let waiting = std::mem::take(&mut self.waiting);
            let count = waiting.len();
            for Equation { one, other, origin } in waiting {
                self.equate(&one, &other, origin);
            }
            if count <= self.waiting.len() {
                return;
            }
        }
    }

    /// After `finish`, it has no unknown.
    pub(crate) fn value(&self, level: &Level) -> Level {
        let fitted = level.replacing(LevelVariable::Unfitted, &Level::logic());
        self.order.simplified(&self.resolved(&fitted))
    }

    pub(crate) fn values(&self, levels: &[Level]) -> Vec<Level> {
        levels.iter().map(|it| self.value(it)).collect()
    }

    /// The same, as a header has them. There are none if one is too large.
    pub(crate) fn in_header(&self, levels: &[Level]) -> Option<Vec<types::Level>> {
        let mut written = Vec::new();
        for level in levels {
            written.push(self.value(level).in_header()?);
        }
        Some(written)
    }
}

fn has_unknown(level: &Level) -> bool {
    level
        .terms()
        .iter()
        .any(|it| matches!(it.0, LevelVariable::Unknown(_)))
}
