// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type whose name keeps its invariants, so that a ghost field may cite a bound's members.

use crate::data::{has_ghost_fields, own_invariant};
use crate::generics::Generics;
use crate::terms::{call, generated, library, list, name_of, record, variable, word};
use crate::values::{Arguments, Node, Value, Values};
use crate::witnesses::pass_all;
use crate::writing::{Draft, description, draft};
use crate::{Error, Written};
use antt::Term;
use types::{DataRef, Head, HeadRef, ItemRef, ParameterRef, TraitRef, TypeRef};

/// The suffix of `describe_bounds`'s definition. No method has this name, since `Self` is a keyword.
pub const BOUNDS: &str = "-Self-bounds";

fn declarations() -> Term {
    Term::project(variable("its-context"), "declarations")
}

impl<'a> Values<'a> {
    pub fn kept_for(&self, ty: &Value<'a>) -> Option<Term> {
        for (other, name) in &self.kept {
            if self.is_same_type(other, ty) {
                return Some(variable(name));
            }
        }
        None
    }

    /// What its name keeps in `its-context`. This cites a generated definition, which `check_kept` checks.
    pub fn draft_invariants(
        &mut self,
        declared: DataRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<Draft<'a>, Error> {
        let item = declared.item();
        let cited = generated(item, &["contracts"], "kept_invariants");
        let mut kept = draft(cited.at_levels(at.describe_levels()).apply(declarations()));

        for argument in &self.with_inner_parts(declared, at)? {
            if self.is_constant(argument) {
                kept = kept.apply(description(argument));
            } else if self.trait_of(argument).is_none() {
                let source = draft(word("source_in").apply(variable("its-context")));
                kept = kept.apply(draft(word("seen")).apply(source.apply(description(argument))));
            }
        }

        let bounds = format!("{}{BOUNDS}", name_of(item.get()));
        Ok(kept.apply(pass_all(Term::global(&library(item.krate()), &bounds), at)))
    }

    fn invariants_of(&mut self, declared: DataRef<'a>, at: &Arguments<'a>) -> Result<Term, Error> {
        let kept = self.draft_invariants(declared, at)?;
        self.write(kept)
    }

    fn invariants_of_field(
        &mut self,
        (inner, ty): (DataRef<'a>, TypeRef<'a>),
        own: &Arguments<'a>,
    ) -> Result<Term, Error> {
        let value = self.evaluate(ty, own)?;
        match &self.node(&value) {
            Node::Built(_, at) => self.invariants_of(inner, at),
            _ => Err(Error::NotDescribedYet),
        }
    }
}

/// Copies its bounds' associated types, and their members field by field, into the generated record of them.
pub fn describe_bounds<'a>(
    written: Written<'a>,
    declared: DataRef<'a>,
) -> Result<(Term, Term), Error> {
    let (item, mut bounds) = (written.item, Vec::new());
    let mut generics = Generics::new(item, &[])?;
    let own = generics.own.clone();

    let mut ty = generated(item, &["contracts"], "Bounds").at_levels(own.describe_levels());
    for argument in &generics.values.with_inner_parts(declared, &own)? {
        if generics.values.is_constant(argument) {
            ty = ty.apply(generics.values.describe(argument)?);
        } else if generics.values.trait_of(argument).is_none() {
            ty = ty.apply(Term::project(generics.values.describe(argument)?, "Value"));
        }
    }

    let variables = written.choices.derived.get(&item.id());
    for (name, fields) in variables.ok_or(Error::NoPlace)? {
        let mut copy = Vec::new();
        for field in fields {
            copy.push((field.as_str(), Term::project(variable(name), field)));
        }
        bounds.push((
            name.as_str(),
            if copy.is_empty() {
                variable(name)
            } else {
                record(copy)
            },
        ));
    }
    Ok(generics.into_function(ty, record(bounds)))
}

/// A term that checks only if the name keeps the ghost fields, and then the invariants of the fields' types.
pub fn check_kept<'a>(written: Written<'a>, declared: DataRef<'a>) -> Result<Term, Error> {
    let mut generics = Generics::new(written.item, &[])?;
    if has_ghost_fields(written) && has_dropped_namesake(written.item, &mut generics)? {
        return Err(Error::AmbiguousName);
    }
    let (own, values) = (generics.own.clone(), &mut generics.values);

    let mut parts = Vec::new();
    if has_ghost_fields(written) {
        let claims = own_invariant(written, declared, values, &own)?;
        parts.push(call(word("own_invariant"), vec![declarations(), claims]));
    } else {
        parts.push(word("no_invariant"));
    }
    for field in declared.kept_in_fields() {
        parts.push(values.invariants_of_field(field, &own)?);
    }

    let both = vec![
        values.invariants_of(declared, &own)?,
        word("kept_invariants").apply(list(parts)),
    ];
    let claim = Term::pi("its-context", word("Context"), call(word("AreSame"), both));
    let (claim, proof) = generics.into_function(claim, Term::lambda("_", word("refl")));
    Ok(call(word("shown"), vec![claim, proof]))
}

/// A bound that the type isn't keyed by has no members here. This says whether another would take its name.
pub fn has_dropped_namesake<'a>(
    item: ItemRef<'a>,
    generics: &mut Generics<'a>,
) -> Result<bool, Error> {
    let mut not_dropped = Vec::new();
    for parameter in item.parameters() {
        if let ParameterRef::Witness(bound) = parameter {
            not_dropped.push(bound.ty.get());
        }
    }
    for ty in item.types() {
        if ty.head() == Head::Dyn {
            for listed in ty.children() {
                not_dropped.push(listed.get());
            }
        }
    }

    for ty in item.types() {
        if let HeadRef::Bound { of, .. } = ty.head_ref()
            && !not_dropped.contains(&ty.get())
            && has_namesake(generics, of, ty)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// A bound's name comes from its trait and its subject. A subject that can't be read here could have any.
fn has_namesake<'a>(
    generics: &mut Generics<'a>,
    of: TraitRef<'a>,
    dropped: TypeRef<'a>,
) -> Result<bool, Error> {
    let own = generics.own.clone();
    let subject = match dropped.children().next() {
        Some(first) => generics.values.evaluate(first, &own).ok(),
        None => None,
    };

    // A trait's parameters are `Self`, any others, and its witness.
    let has_arguments = of.item().generics().parameters().len() > 2;
    for (_, witness) in &generics.asked.clone() {
        let other = generics.values.trait_of(witness).ok_or(Error::NoPlace)?;
        if other.item().name() != of.item().name() {
            continue;
        }
        let (Some(ours), theirs) = (&subject, generics.values.part(witness, 0)?) else {
            return Ok(true);
        };

        let is_the_same = other.id() == of.id()
            && !has_arguments
            && generics.values.is_same_type(ours, &theirs);
        if generics.name_for(ours) == generics.name_for(&theirs) && !is_the_same {
            return Ok(true);
        }
    }
    Ok(false)
}
