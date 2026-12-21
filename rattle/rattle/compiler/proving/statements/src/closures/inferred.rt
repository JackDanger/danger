// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure's `pre` and `post`, where they are read off its body.
//!
//! Each member cites a definition whose body the proof generator gives later. That isn't trusted, since antt
//! checks both the closure and its callers against it, and no other function's statement has it.

use super::Closure;
use crate::callable::method_arguments;
use crate::names::{Named, logic};
use crate::opaque::{opaque_types_reached, with_hidden};
use crate::scope::implicit::signature_with;
use crate::terms::{Selection, Terms};
use crate::{Error, Flaw, Level, Library, Summaries};
use antt::{Definition, Location, Term};
use base::Name;
use types::{FunctionRef, Head, ImplRef, ItemRef, KindRef, LangItem, OwnerRef};

const UNLIKE: Error = Error::IllFormed(Flaw::ClosureUnlikeBody);

#[derive(Clone, Copy, PartialEq)]
#[total]
pub enum Inferred {
    Post,
    PreAndPost,
}

/// Notes how much of a closure's contract is inferred, before it is stated. Its uses allow at most `most`.
pub fn note_inferred(
    closure: Closure<'_>,
    method: ItemRef<'_>,
    most: Inferred,
    summaries: &mut Summaries,
) {
    if closure.syntax.is_some()
        && closure.spec().is_none()
        && !closure.has_clause("ensures")
        && summaries.unless_failed(method.id(), is_at_logic_level(method)) == Some(true)
    {
        let has_none = closure.clauses().is_empty();
        let inferred = if has_none { most } else { Inferred::Post };
        summaries.insert_inferred_members(closure.ty.id(), inferred);
    }
}

/// What is inferred for an impl of one of the `Fn` traits, or for its method.
pub fn inferred_of(summaries: &Summaries, item: ItemRef<'_>) -> Option<Inferred> {
    match calling_impl(item)?.self_ty().head() {
        Head::Named(closure) => summaries.inferred_members(closure),
        _ => None,
    }
}

pub(super) fn calling_impl<'a>(item: ItemRef<'a>) -> Option<ImplRef<'a>> {
    let owner = match item.kind() {
        KindRef::Impl(it) => it,
        KindRef::Function(method) if let OwnerRef::Impl(it) = method.owner() => it,
        _ => return None,
    };
    match owner.trait_of()?.item().lang()? {
        LangItem::Fn | LangItem::FnMut | LangItem::FnOnce => Some(owner),
        _ => None,
    }
}

/// Only that level holds every clause of the functions that a closure may call.
fn is_at_logic_level(method: ItemRef<'_>) -> Result<bool, Error> {
    if let Some(owner) = calling_impl(method)
        && let Some(bound) = owner.implements()
    {
        let terms = Terms::new(owner.item())?;
        return Ok(terms.scope.own().levels_of(bound) == vec![Level::logic()]);
    }
    Ok(false)
}

/// The impl's member, if it is inferred.
pub(super) fn member(
    summaries: &Summaries,
    terms: &mut Terms<'_>,
    is_post: bool,
) -> Result<Option<Term>, Error> {
    let part = match inferred_of(summaries, terms.item) {
        Some(_) if is_post => "post",
        Some(Inferred::PreAndPost) => "pre",
        _ => return Ok(None),
    };

    let methods = calling_impl(terms.item).ok_or(UNLIKE)?.methods();
    let method = methods.first().ok_or(UNLIKE)?.item();
    let at = method_arguments(method, terms.scope.own());
    let cited = terms.cite(Library::Contracts, method, part, &at, Selection::Plain)?;
    Ok(Some(cited))
}

/// A method's `pre`, its `post`, or a field of its `pre`. The body takes what a clause sees of the generics,
/// and then what the member takes. By default it is `⊤`.
pub fn define_inferred(
    method: FunctionRef<'_>,
    part: &str,
    body: Option<Term>,
    location: Location,
) -> Result<Definition, Error> {
    let item = method.item();
    let mut terms = Terms::new(item)?;
    let slots = terms.bind(Selection::Plain, 0)?;
    let binders = slots.then(values_of(&mut terms, method, part == "post")?);

    let sort = if part == "pre" || part == "post" {
        Term::UniverseAboveLevel(0)
    } else {
        Term::UniverseOfBody
    };
    let body = match body {
        Some(given) => given,
        None => binders.lambdas(logic("Trivial")),
    };
    let under = opaque_types_reached(item, method.get().is_async());
    Ok(Definition {
        name: Name::new(&Library::Closures.name_in(item, part)),
        ty: with_hidden(item, under, part, binders.into_pis(sort)),
        body,
        is_opaque: false,
        location: Some(location),
        signature: signature_with(item, item),
    })
}

fn values_of<'a>(
    terms: &mut Terms<'a>,
    method: FunctionRef<'a>,
    is_post: bool,
) -> Result<Named, Error> {
    let (own, owner) = (terms.scope.own(), calling_impl(method.item()));
    let closure = terms.scope.evaluate(owner.ok_or(UNLIKE)?.self_ty(), &own)?;
    let signature = terms.signature(method, &own)?;
    let [result, _, tuple] = signature.as_slice() else {
        return Err(UNLIKE);
    };

    let mut values = Named::new();
    values.push("self", terms.value_type(&closure)?);
    values.push("arguments", terms.value_type(tuple)?);
    if is_post {
        values.push("result", terms.value_type(result)?);
        if method.item().name() == "call_mut" {
            values.push("after", terms.value_type(&closure)?);
        }
    }
    Ok(values)
}
