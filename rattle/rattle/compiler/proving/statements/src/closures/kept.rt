// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `FnMut` with a written `ensures` also keeps each capture that it only reads, if its next call needs that.
//!
//! This only adds to what the closure has to prove, so it is safe to go by its clauses' text.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use super::{Closure, clauses_of, names_in_scope, result_members};
use crate::clauses::{conjunction, field_name, fields_of};
use crate::names::{Named, logic};
use crate::stating::{Stated, Written};
use crate::summary::Wording;
use crate::terms::{Selection, Terms};
use crate::{Error, Flaw, Library, Summaries};
use antt::Term;
use base::{Name, checked};
use syntax::Clause;
use types::{ItemRef, KindRef};

/// The part of such a `call_mut` that is its `ensures` without the kept captures.
pub const BESIDE_KEPT: &str = "ensures-beside_kept";

/// The shape of such a `post`, for the proof generator.
#[derive(Drop)]
pub struct Kept {
    pub captures: Vec<String>,
    /// The written clauses' fields. With none, the `post` is a product.
    pub fields: Vec<String>,
}

pub(crate) fn note(summaries: &mut Summaries, closure: Closure<'_>, method: ItemRef<'_>) {
    let (mut captures, mut fields) = (Vec::new(), Vec::new());
    for capture in kept_captures(summaries, closure) {
        captures.push(String::from(capture));
    }
    let (Ok(clauses), false) = (&clauses_of(closure, "ensures"), captures.is_empty()) else {
        return;
    };

    for (index, clause) in clauses.iter().enumerate() {
        if clause.name().is_some() || clauses.len() > 1 {
            fields.push(field_name(clause, index));
        }
    }
    summaries.insert_kept(method.id(), Kept { captures, fields });
}

/// Only a goal cites it. It takes `this-call`, the method's parameters and its result.
pub(crate) fn define_beside_kept(written: &Written<'_>, stated: &mut Stated) -> Result<(), Error>
    panics_only_if { AnttMayPanic }
{
    let (Some(closure), KindRef::Function(method), Some(_)) = (
        written.closure,
        written.item.kind(),
        written.summaries.kept(written.item.id()),
    ) else {
        return Ok(());
    };
    let mut terms = Terms::new(written.item)?;
    let (binders, own) = (terms.bind(Selection::Plain, 0)?, terms.scope.own());
    let signature = terms.signature(method, &own)?;
    let [result, receiver, tuple] = signature.as_slice() else {
        return Err(Error::IllFormed(Flaw::ClosureUnlikeBody));
    };
    let mut values = Named::new().with("_", logic("ThisCall"));
    values.push("_", terms.value_type(receiver)?);
    values.push("_", terms.value_type(tuple)?);
    values.push("_", terms.value_type(result)?);

    let this = binders.len().saturating_add(1);
    let (arguments, captures) = (this.saturating_add(1), this.saturating_add(3));
    let names = Named::new()
        .with("_", Term::project(Term::Local(this), "old"))
        .then(names_in_scope(written, &terms, closure, captures, arguments)?)
        .then(result_members(&mut terms, result)?)
        .with("result", Term::Local(this.saturating_add(2)))
        .with("after", Term::project(Term::Local(this), "new"));
    let claim = logic("Raised").apply(conjunction(written, &clauses_of(closure, "ensures")?)?);

    let body = values.lambdas(names.into_lets(claim));
    let ty = values.into_pis(Term::UniverseAboveLevel(0));
    written.define(stated, Library::Closures, BESIDE_KEPT, binders, ty, body);
    Ok(())
}

/// Each is named in some clause, and no clause says what becomes of it.
pub(super) fn kept_captures<'a>(summaries: &Summaries, closure: Closure<'a>) -> Vec<&'a str> {
    let mut kept = Vec::new();
    for variant in closure.ty.get().variants() {
        for (index, capture) in variant.fields().iter().enumerate() {
            if summaries.only_reads(closure.ty.id(), checked::to_u32(index))
                && closure.has_clause("ensures")
                && closure.reads(capture.name())
                && !closure.reads(&format!("after.{}", capture.name()))
            {
                kept.push(capture.name());
            }
        }
    }
    kept
}

/// For `call_mut`'s summary.
pub(crate) fn add_wordings(summaries: &Summaries, closure: Closure<'_>, all: &mut Vec<Wording>)
    panics_only_if { AnttMayPanic }
{
    for capture in kept_captures(summaries, closure) {
        let text = format!("after.{capture} ≡ {capture}");
        all.push(Wording::of_term("ensures", text.as_str()));
    }
}

/// The written `ensures` come first. If they are named, each capture `x` adds a field `keeps-x`.
pub(super) fn with_kept(
    written: &Written<'_>,
    clauses: &[Clause<'_>],
    kept: &[&str],
    captures: usize,
) -> Result<Term, Error> {
    if clauses.len() > 1 || clauses.iter().any(|it| it.name().is_some()) {
        let mut fields = fields_of(written, clauses)?;
        for capture in kept {
            fields.push(&format!("keeps-{capture}"), is_kept(capture, captures));
        }
        return Ok(Term::RecordType(Box::new(fields.into_fields())));
    }

    let mut claims = vec![conjunction(written, clauses)?];
    for capture in kept {
        claims.push(is_kept(capture, captures));
    }

    let mut all = claims.pop().unwrap_or(logic("⊤"));
    while let Some(earlier) = claims.pop() {
        all = Named::new().with("_", earlier).into_sigmas(all);
    }
    Ok(all)
}

fn is_kept(capture: &str, captures: usize) -> Term {
    quote::cite("std", "Path", "◌≡◌")
        .apply(Term::project(Term::Variable(Name::new("after")), capture))
        .apply(Term::project(Term::Local(captures), capture))
}
