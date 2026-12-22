// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The ghost members that an impl leaves out.
//!
//! A proof's answer goes through two definitions. `IMPL-NAME-as-type` fixes its type without it, and
//! `IMPL-NAME-in-proofs` holds it. The prover makes the second opaque.

use super::{Member, before_member, ghost_binders, ghost_value};
use crate::names::{Library, Named, logic, part_name};
use crate::scope::{Slot, Value};
use crate::stating::{Stated, Written};
use crate::terms::{Selection, Terms};
use crate::{Error, Ghost};
use antt::{Location, Term};
use base::Name;
use types::{KindRef, Origin, TraitRef};

/// A member that an impl leaves out, and doesn't leave to its default. This is only for messages.
#[derive(Drop)]
pub struct Owed {
    pub location: Location,
    pub of: Name,
    pub member: Name,
    /// Its type as its trait wrote it, and that trait's crate.
    pub ty: Name,
    pub krate: Name,
    /// The name that the author gives it, and the arguments that it takes.
    pub answer: Name,
    pub parameters: Vec<String>,
}

/// A trait's `NAME-as-type`, for each member with no default. It is a record, so that its sort is known.
pub(super) fn define_types(
    written: &Written<'_>,
    terms: &mut Terms<'_>,
    ghosts: &[Member<'_>],
    parameters: usize,
    stated: &mut Stated,
) -> Result<(), Error> {
    for (index, member) in ghosts.iter().enumerate() {
        if let (Some(ty), None, Some(earlier)) = (member.ty, member.value, ghosts.get(..index)) {
            let own = terms.bind_some(Selection::Plain, 0, parameters)?;
            let fields = Named::new()
                .with("it", before_member(written, index, ty))
                .with("is-large", logic("Large"));
            written.define(
                stated,
                Library::Contracts,
                &format!("{}-as-type", member.name),
                ghost_binders(written, earlier, own)?,
                Term::UniverseAboveLevel(1),
                Term::Telescope(Box::new(fields.into_fields())),
            );
        }
    }
    Ok(())
}

pub(super) fn define_answers<'a>(
    written: &Written<'a>,
    terms: &mut Terms<'a>,
    witness: &Value<'a>,
    given: &[Member<'_>],
    declared: &[Ghost],
    stated: &mut Stated,
) -> Result<(), Error> {
    for index in 0..declared.len() {
        if !is_owed(written, &declared[index], given) {
            continue;
        }
        let name = declared[index].name.as_str();

        let mut ty = terms.cite_trait(witness, &format!("{name}-as-type"))?;
        for earlier in 0..index {
            ty = ty.apply(ghost_value(written, terms, witness, given, declared, earlier)?);
        }
        let names = super::names_in_members(terms, witness, declared)?;
        define_answer(written, terms, name, names.into_lets(ty), stated)?;
    }
    Ok(())
}

fn define_answer<'a>(
    written: &Written<'a>,
    terms: &mut Terms<'a>,
    name: &str,
    ty: Term,
    stated: &mut Stated,
) -> Result<(), Error> {
    let part = format!("{name}-as-type");
    let (binders, sort) = (
        terms.bind(Selection::Plain, 0)?,
        Term::UniverseAboveLevel(1),
    );
    written.define(stated, Library::Contracts, &part, binders, sort, ty);

    let answer = Term::OrElse(
        Box::new(from_author(written, terms, Library::Impls, name)),
        Box::new(from_author(written, terms, Library::ImplProofs, name)),
    );
    let fields = Named::new()
        .with("it", answer)
        .with("is-large", logic("large"));
    written.define(
        stated,
        Library::Contracts,
        &format!("{name}-in-proofs"),
        terms.bind(Selection::Plain, 0)?,
        cite_own(written, terms, &part)?,
        fields.into_record(),
    );
    Ok(())
}

/// What `specs/Impls.antt` gives, or else the proof's answer. Only the former can replace a default.
pub(super) fn value<'a>(
    written: &Written<'a>,
    terms: &mut Terms<'a>,
    member: &Ghost,
) -> Result<Term, Error> {
    let KindRef::Impl(it) = written.item.kind() else {
        return Err(Error::MissingGhostMember);
    };
    if it.get().origin() != Origin::Written {
        return Err(Error::MissingGhostMember);
    }

    let name = member.name.as_str();
    if member.has_default {
        return Ok(from_author(written, terms, Library::Impls, name));
    }

    let sealed = cite_own(written, terms, &format!("{name}-in-proofs"))?;
    Ok(Term::OrElse(
        Box::new(from_author(written, terms, Library::Impls, name)),
        Box::new(Term::project(sealed, "it")),
    ))
}

fn is_owed(written: &Written<'_>, declared: &Ghost, given: &[Member<'_>]) -> bool {
    !declared.has_default && is_left_out(written, declared, given)
}

fn is_left_out(written: &Written<'_>, declared: &Ghost, given: &[Member<'_>]) -> bool {
    let name = declared.name.as_str();
    !given.iter().any(|it| it.name == name) && super::constant_of_impl(written, declared).is_none()
}

fn cite_own<'a>(written: &Written<'a>, terms: &mut Terms<'a>, part: &str) -> Result<Term, Error> {
    let own = terms.scope.own();
    terms.cite(
        Library::Contracts,
        written.item,
        part,
        &own,
        Selection::Plain,
    )
}

/// `IMPL-NAME`, at the impl's own variables.
fn from_author(written: &Written<'_>, terms: &Terms<'_>, library: Library, name: &str) -> Term {
    let mut value = library.cite(written.item.path(), name);
    for variable in 0..plain_names(terms.scope.slots()).len() {
        value = value.apply(Term::Local(variable));
    }
    value
}

pub(super) fn note(
    written: &Written<'_>,
    of: TraitRef<'_>,
    slots: &[Slot],
    given: &[Member<'_>],
    stated: &mut Stated,
) -> Result<(), Error> {
    let summary = written.summaries.required(of.id())?;
    for declared in summary.ghosts.as_slice() {
        let name = declared.name.as_str();
        let replaces_default = declared.has_default
            && written.summaries.is_specified(written.item, name)
            && is_left_out(written, declared, given);
        if replaces_default && has_foreign_method(written) {
            return Err(Error::ForeignSpecified);
        }
        if !replaces_default && !is_owed(written, declared, given) {
            continue;
        }

        let (part, mut ty) = (format!("{name}-type"), Name::new("_"));
        for wording in summary.wordings.as_slice() {
            if wording.part.as_str() == part.as_str() {
                ty = wording.text.clone();
            }
        }
        stated.owed.push(Owed {
            location: written.location(),
            of: Name::new(of.item().name()),
            member: declared.name.clone(),
            ty,
            krate: Name::new(of.item().krate()),
            answer: Name::new(&part_name(written.item.path(), name)),
            parameters: plain_names(slots),
        });
    }
    Ok(())
}

fn has_foreign_method(written: &Written<'_>) -> bool {
    let KindRef::Impl(it) = written.item.kind() else {
        return false;
    };
    it.methods().iter().any(|method| method.get().is_foreign())
}

fn plain_names(slots: &[Slot]) -> Vec<String> {
    let mut names = Vec::new();
    for slot in slots {
        if Selection::Plain.has(slot.sort) {
            names.push(slot.name.clone());
        }
    }
    names
}
