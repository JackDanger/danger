// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type whose values depend on its bounds or constants, by the member `given` of its `impl Model`.
//!
//! Its declaration has no members, so there a value is a function of that one. Each mention applies it.

use crate::data::kept::has_dropped_namesake;
use crate::generics::Generics;
use crate::terms::{library, name_of};
use crate::traits::ghost_members;
use crate::values::Arguments;
use crate::witnesses::pass_all;
use crate::writing::Draft;
use crate::{Error, Written};
use antt::Term;
use types::{Head, ImplRef, ItemRef, ParameterRef};

/// The suffix of `describe_given`'s definition. No method has this name, since `Self` is a keyword.
pub const GIVEN: &str = "-Self-given";

/// The member's type and its value.
pub fn written_given(model: Written<'_>) -> Result<(Term, Term), Error> {
    for it in ghost_members(model.syntax) {
        if let (Some(ty), Some(value)) = (it.ty, it.value)
            && it.name == "given"
        {
            return Ok((model.snippet_over_types(ty), model.snippet(value)));
        }
    }
    Err(Error::NoPlace)
}

/// The member, as a function of the type's parameters and their bounds.
pub fn describe_given(written: Written<'_>, model: Written<'_>) -> Result<(Term, Term), Error> {
    let mut generics = Generics::new(written.item, &[])?;
    if has_dropped_namesake(written.item, &mut generics)?
        || !written.item.generics().levels().is_empty()
    {
        return Err(Error::AmbiguousName);
    }
    let (ty, value) = written_given(model)?;
    Ok(generics.into_function(ty, value))
}

/// The member is read in the type's scope, so a bound's name has to mean the same in the impl's.
pub fn check_bounds(model: ImplRef<'_>) -> Result<(), Error> {
    for argument in model.self_ty().children() {
        if !matches!(argument.head(), Head::Parameter(_)) {
            return Err(Error::AmbiguousName);
        }
    }

    let mut traits = Vec::new();
    for parameter in model.item().parameters() {
        if let ParameterRef::Witness(bound) = parameter {
            traits.push(bound.of);
            for implied in bound.of.implied_bounds() {
                traits.push(implied.of);
            }
        }
    }

    while let Some(of) = traits.pop() {
        // A trait's parameters are `Self`, any others, and its witness.
        let has_arguments = of.item().generics().parameters().len() > 2;
        for other in &traits {
            if other.item().name() == of.item().name() && (other.id() != of.id() || has_arguments) {
                return Err(Error::AmbiguousName);
            }
        }
    }
    Ok(())
}

pub fn draft_given<'a>(item: ItemRef<'a>, at: &Arguments<'a>) -> Draft<'a> {
    let name = format!("{}{GIVEN}", name_of(item.get()));
    pass_all(Term::global(&library(item.krate()), &name), at)
}
