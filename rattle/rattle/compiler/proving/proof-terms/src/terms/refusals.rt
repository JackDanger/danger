// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What happens when `statements` can't write something that a body mentions, or the walk has lost it.
//!
//! Nearly every term cites a type, so citing one returns no `Result`. It leaves a hole, and the builder
//! keeps the cause and stops before the next statement.

use crate::builder::Builder;
use crate::handles::Point;
use crate::ownership::values::Typed;
use crate::terms::expr::Expr;
use crate::{Blame, Unsupported};
use antt::Term;
use limits::Limit;
use statements::{Error, Feature, if_stated};

pub(crate) fn refusal_for(point: Point<'_>, error: Error) -> Unsupported {
    let mut refusal = Unsupported::at(point, cause_of(error));
    if matches!(error, Error::IllFormed(_)) {
        refusal.3 = Blame::Compiler;
    }
    refusal
}

fn cause_of(error: Error) -> &'static str {
    match error {
        Error::AmbiguousName => "an item with two generics that proofs would give the same name",
        Error::BoundsOutOfOrder => "a bound that mentions an associated type of a later bound",
        Error::EndlessBound => "a callee whose bounds lead back to themselves",
        Error::AtSearchLimit =>
            "bounds that are circular, or too large or deep for `--search-depth`",
        Error::Reached(Limit::ImpliedBounds) =>
            "an item with more bounds than `--max-implied-bounds` allows",
        Error::UnknownGhostArguments => "a type whose ghost parameters nothing gives",
        Error::Unsupported(Feature::BoundOnCycle) =>
            "a use of a bound on a trait's parameter that leads back to that trait",
        Error::Unsupported(Feature::RoutesDiffer) =>
            "two bounds that lead to one trait, and may get different impls of it; a `where` for that trait may help",
        Error::Unsupported(Feature::BuiltInWitness) => "this built-in impl",
        Error::Unsupported(Feature::BoundAtOtherLifetimes) =>
            "a type that keeps a bound with lifetimes, in or around a generic associated type",
        Error::Unsupported(Feature::FamiliesUnderBinder) =>
            "giving a generic associated type another that has a lifetime, beside a lifetime of a `for<'a>`",
        Error::Unsupported(Feature::Dyn) => "a `dyn` of this trait",
        Error::Unsupported(Feature::Closure | Feature::OtherType) => "a type that the logic lacks",
        // The others are about an item's own declaration, so citing one doesn't give them.
        other => other.message(),
    }
}

/// Something that an earlier pass, or this crate, should have ruled out. No proof shows that yet.
#[derive(Clone, Copy)]
pub(crate) enum Flaw {
    /// A type has fewer lifetimes or parts than its head needs.
    IllKinded,
    /// A value's type isn't of the form that its use needs.
    IllTyped,
    /// An item's type names a parameter or a lifetime for which there is no argument.
    NoArgument,
    NoField,
    /// The body or the plan names an item that is missing, or is of another kind.
    NoItem,
    /// No input has the MIR of a function or of a declaration.
    NoMir,
    /// The MIR has no term for a type that a statement passes on.
    NoTerm,
    /// A scope lacks the slot, or the path to it, that one of its values has.
    NoSlot,
    /// A contract lacks a constraint that another list of its constraints has.
    NoConstraint,
    /// The derivation's steps don't follow the body, or one that has goals has no name.
    OutOfStep,
    /// A callee's levels aren't among those of the function's uses.
    NoInstance,
    /// An exit has no block or loop to leave.
    NoTarget,
    /// A claim or a statement isn't in its function's file.
    NoText,
    /// The body or its derivation mentions something that the function doesn't have.
    OutOfRange,
}

impl Flaw {
    pub(crate) fn message(self) -> &'static str {
        match self {
            Flaw::IllKinded => "internal error: a type lacks some of its parts",
            Flaw::IllTyped => "internal error: a value's type doesn't fit its use",
            Flaw::NoArgument => "internal error: an item has too few generic arguments",
            Flaw::NoField => "internal error: a type lacks a variant or a field",
            Flaw::OutOfStep => "internal error: the derivation doesn't follow the body",
            Flaw::NoInstance => "internal error: a callee's levels weren't inferred",
            Flaw::NoTarget => "internal error: an exit leaves more blocks than there are",
            Flaw::NoItem => "internal error: a function mentions an unknown item",
            Flaw::NoMir => "internal error: an item's MIR is missing",
            Flaw::NoTerm => "internal error: a type has no term in the MIR",
            Flaw::NoSlot => "internal error: a generic variable isn't in its scope",
            Flaw::NoConstraint => "internal error: a contract lacks one of its constraints",
            Flaw::NoText => "internal error: a span isn't in its function's file",
            Flaw::OutOfRange => "internal error: a body mentions something that it doesn't have",
        }
    }
}

impl<'a> Builder<'a> {
    /// It refuses the function, whatever the caller does with the result.
    pub(crate) fn flawed(&self, flaw: Flaw) -> Unsupported {
        self.keep(Unsupported::flaw_at(self.walk.point, flaw))
    }

    /// It also stands in for a term.
    pub(crate) fn no_term(&self, flaw: Flaw) -> Expr<'a> {
        self.flawed(flaw);
        self.unstated()
    }

    pub(crate) fn found<T: Drop>(&self, it: Option<T>, flaw: Flaw) -> Result<T, Unsupported> {
        match it {
            Some(it) => Ok(it),
            None => Err(self.flawed(flaw)),
        }
    }

    /// An error refuses the function, whatever the caller does with it.
    pub(crate) fn stated<T: Drop>(&self, outcome: Result<T, Error>) -> Result<T, Unsupported> {
        match outcome {
            Ok(it) => Ok(it),
            Err(error) => Err(self.keep(refusal_for(self.walk.point, error))),
        }
    }

    pub(crate) fn refuse(&self, cause: &'static str) -> Unsupported {
        self.keep(Unsupported::at(self.walk.point, cause))
    }

    pub(crate) fn keep(&self, refusal: Unsupported) -> Unsupported {
        self.refusal.set(self.refusal.get().or(Some(refusal)));
        refusal
    }

    /// Refuses the function, and stands in for something that this path should have.
    pub(crate) fn lost(&self, cause: &'static str) -> Typed<'a> {
        self.refuse(cause);
        Typed::fixed(self.unstated())
    }

    /// Only a fault refuses the function. After any other error, the caller may try another way.
    pub(crate) fn tried<T: Drop>(&self, outcome: Result<T, Error>) -> Option<T> {
        self.stated(if_stated(outcome)).ok()?
    }

    /// Gives the first refusal.
    pub(crate) fn check_stated(&self) -> Result<(), Unsupported> {
        match self.refusal.get() {
            Some(refusal) => Err(refusal),
            None => Ok(()),
        }
    }

    pub(crate) fn import_stated(
        &self,
        term: Result<Term, Error>,
        variables: &[Expr<'a>],
    ) -> Expr<'a> {
        match self.stated(term) {
            Ok(it) => self.import(&it, variables),
            Err(_) => self.unstated(),
        }
    }

    /// Each is different, so that no two types share a row.
    pub(crate) fn unstated(&self) -> Expr<'a> {
        self.exprs.at(self.exprs.hole())
    }
}
