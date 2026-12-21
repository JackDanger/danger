// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function's path that is used as a closure. The closure's clauses cite that function's.

use super::inferred::calling_impl;
use super::{Closure, field_of_tuple};
use crate::callable::{declared_method, is_raised, method_arguments, parameter_count};
use crate::clauses::reads;
use crate::names::{Library, Named, logic};
use crate::scope::Arguments;
use crate::summary::Wording;
use crate::terms::{Selection, Terms};
use crate::{Error, Flaw, Level, Summaries, Summary, is_generic_method, is_main, opaque_types_in};
use antt::Term;
use base::ItemId;
use types::location::takes_location;
use types::{FunctionRef, Head, Item, ItemRef, KindRef, OwnerRef, Ty, TypeRef};

const UNLIKE: Error = Error::IllFormed(Flaw::ClosureUnlikeBody);

/// What such a closure's body does.
#[derive(Drop)]
pub enum PathBody {
    Calls(PathCall),
    /// Nothing uses the closure's impls, so it requires `⊥`.
    Unreachable,
}

#[derive(Drop)]
pub struct PathCall {
    /// The closure's method, whose table has gained the call's types.
    pub header: Item,
    /// The function, or the trait's method.
    pub callee: ItemId,
    pub levels: Vec<types::Level>,
    /// A method's, with the method's index in its trait.
    pub witness: Option<(Ty, u32)>,
    pub arguments: Vec<Ty>,
}

/// The function that a path names. Its types are in the closure's scope.
#[derive(Drop)]
pub struct Referent<'a> {
    /// For a trait's method it is the impl's, unless the witness is a bound.
    pub function: FunctionRef<'a>,
    /// The witness, and the trait's method with its index.
    pub method: Option<(TypeRef<'a>, u32, FunctionRef<'a>)>,
    /// A method has only its own here.
    pub arguments: Vec<TypeRef<'a>>,
    /// A method's are its witness's.
    pub levels: &'a [types::Level],
    summary: &'a Summary,
    /// An impl's method has its trait's `requires` and `ensures`.
    clauses: &'a Summary,
}

impl PathBody {
    fn check<'a>(
        &'a self,
        summaries: &'a Summaries,
        method: ItemRef<'a>,
        is_pointed_to: bool,
    ) -> Result<(), Error> {
        let PathBody::Calls(call) = self else {
            return Ok(());
        };
        match &call.referent(summaries, method)? {
            Some(it) if is_pointed_to && it.is_long_with_contract() => Err(
                Error::LongPointerWithContract,
            ),
            Some(referent) => referent.check(),
            None => Ok(()),
        }
    }
}

/// For an impl of one of the `Fn` traits, or its method.
fn body_of<'a>(summaries: &'a Summaries, item: ItemRef<'_>) -> Option<&'a PathBody> {
    match calling_impl(item)?.self_ty().head() {
        Head::Named(closure) => summaries.path_body(closure),
        _ => None,
    }
}

/// Whether such an impl or method is of a path that nothing calls as a closure.
pub fn is_uncalled_path(summaries: &Summaries, item: ItemRef<'_>) -> bool {
    matches!(body_of(summaries, item), Some(PathBody::Unreachable))
}

/// The function whose contract such an impl or method has, if its closure is a path.
pub fn referent_of<'a>(
    summaries: &'a Summaries,
    item: ItemRef<'a>,
) -> Result<Option<Referent<'a>>, Error> {
    match body_of(summaries, item) {
        Some(PathBody::Calls(call)) => call.referent(summaries, item),
        _ => Ok(None),
    }
}

impl PathCall {
    fn referent<'a>(
        &'a self,
        summaries: &'a Summaries,
        header: ItemRef<'a>,
    ) -> Result<Option<Referent<'a>>, Error> {
        let Ok(body) = header.items().check(&self.header) else {
            return Err(UNLIKE);
        };
        let (types, mut arguments) = (body.types(), Vec::new());
        for ty in &self.arguments {
            arguments.push(*types.get(ty.index() as usize).ok_or(UNLIKE)?);
        }
        let (function, method) = self.resolve(body, &types).ok_or(UNLIKE)?;

        // The closure's definitions are only for the opaque types in its header.
        if is_main(function.item().get())
            || opaque_types_in(body).len() > opaque_types_in(header).len()
        {
            return Ok(None);
        }
        Ok(Some(Referent {
            function,
            method,
            arguments,
            levels: &self.levels,
            summary: summaries.required(function.id())?,
            clauses: summaries.required(declared_method(function).unwrap_or(function.id()))?,
        }))
    }

    fn resolve<'a>(
        &self,
        body: ItemRef<'a>,
        types: &[TypeRef<'a>],
    ) -> Option<(FunctionRef<'a>, Option<(TypeRef<'a>, u32, FunctionRef<'a>)>)> {
        let declared = function_in(body, self.callee)?;
        let Some((ty, index)) = self.witness else {
            return Some((declared, None));
        };

        let witness = *types.get(ty.index() as usize)?;
        let id = match witness.head() {
            Head::Impl(owner) => owner.child(declared.item().name()),
            _ => self.callee,
        };
        Some((function_in(body, id)?, Some((witness, index, declared))))
    }
}

fn function_in<'a>(user: ItemRef<'a>, id: ItemId) -> Option<FunctionRef<'a>> {
    match user.items().find(id)?.kind() {
        KindRef::Function(function) => Some(function),
        _ => None,
    }
}

/// Notes what such a closure's body does. It refuses a contract that no closure can have.
pub(crate) fn note(
    closure: Closure<'_>,
    method: ItemRef<'_>,
    found: PathBody,
    summaries: &mut Summaries,
) -> Result<(), Error> {
    let forwarder = method
        .items()
        .get()
        .find_child(closure.ty.id(), body::CLOSURE_AS_FUNCTION);
    found.check(summaries, method, forwarder.is_some())?;
    summaries.insert_path_body(closure.ty.id(), found);
    Ok(())
}

/// Gives a method of such a closure what its function's summary says.
pub(crate) fn summarize<'a>(summaries: &'a Summaries, method: ItemRef<'a>, summary: &mut Summary) {
    if is_uncalled_path(summaries, method) {
        add_wording(summary, "requires", "that it is never called");
    }

    // `note` has reported any error.
    let Ok(Some(referent)) = &referent_of(summaries, method) else {
        return;
    };
    for keyword in ["requires", "ensures", "total_if"] {
        if referent.has(keyword) {
            let name = referent.function.item().name();
            add_wording(summary, keyword, &format!("the {keyword} of {name}"));
        }
    }
    summary.is_marked_total = false;
    summary.never_panics = false;
    summary.may_be_total = referent.has("total_if");
    summary.has_limit = referent.has("allows");
    summary.has_guarantees = summary.has_limit;

    // A generic argument may be an unconfined impl.
    let is_generic = !referent.function.item().generics().parameters().is_empty();
    let named = referent.summary;
    summary.is_unconfined = named.is_unconfined || summary.is_unconfined && is_generic;
}

/// Whether it is the method that calls a path's function. Its limit is then that function's.
pub(crate) fn is_of_path(summaries: &Summaries, method: ItemRef<'_>) -> bool {
    method.name() != "drop" && matches!(&referent_of(summaries, method), Ok(Some(_)))
}

/// No clause can name a function's location, so this one stands for whichever the closure passes.
fn any_location() -> Term {
    Term::global(
        &Library::Contracts.path("core"),
        "panicking-Location-make-Unknown",
    )
}

fn add_wording(summary: &mut Summary, part: &str, text: &str) {
    summary.wordings.push(Wording::unparsed(part, text));
}

impl<'a> Referent<'a> {
    fn check(&self) -> Result<(), Error> {
        let (summary, clauses) = (self.summary, self.clauses);
        if !clauses.ghosts.is_empty() {
            Err(Error::PathWithGhosts)
        } else if summary.has_starred {
            Err(Error::PathWithStarred)
        } else if !summary.is_plain {
            Err(Error::PathWithoutPlain)
        } else {
            Ok(())
        }
    }

    /// Whether a pointer to it would lose a clause. One to a long function goes by way of a closure.
    fn is_long_with_contract(&self) -> bool {
        parameter_count(self.function) > limits::TUPLE_WIDTH
            && (self.has("requires") || self.has("ensures"))
    }

    /// Whether its `requires`, `ensures`, `total_if` or `allows` may say something.
    pub fn has(&self, keyword: &str) -> bool {
        let (summary, clauses) = (self.summary, self.clauses);
        let is_member = matches!(self.function.owner(), OwnerRef::Trait(..))
            && !is_generic_method(self.function);
        match keyword {
            "requires" => clauses.has_requires,
            "ensures" => clauses.has_ensures,
            "total_if" => is_member || summary.may_be_total,
            "allows" => {
                is_member
                    || summary.may_be_total
                    || summary.never_panics
                    || summary.has_guarantees
                    || crate::allowance_of(summary).restricts()
            }
            _ => false,
        }
    }

    /// Whether that clause may depend on `this-call`, which a spec can bind by any name.
    pub fn reads_call(&self, keyword: &str) -> bool {
        let clauses = self.clauses;
        clauses.has_limit
            || keyword == "ensures" && self.function.get().is_async()
            || clauses.wordings.iter().any(|it| it.part.as_str() == keyword
                && reads(it.text.as_str(), "this-call"))
    }

    /// The body of `pre` or `post`. The result is the variable after `tuple`. Neither sees `this-call`, so a
    /// `requires` that reads it has to hold at every call, and an `ensures` holds at some.
    pub(crate) fn member(
        &self,
        summaries: &Summaries,
        terms: &mut Terms<'a>,
        keyword: &str,
        tuple: usize,
    ) -> Result<Term, Error> {
        let mut calls = Named::new();
        let mut this_call = logic("first_call").apply(logic("no_model"));
        if self.reads_call(keyword) {
            calls.push("this-call", logic("ThisCall"));
            this_call = Term::Innermost(0);
        }

        // The closure's level may be below the logic's.
        let mut part = String::from(keyword);
        if is_raised(summaries, self.function, keyword)? {
            part.push_str("-as-written");
        }

        let clause = self.cite(terms, &part)?.apply(logic("no_ghosts"));
        let claim = self.at_values(clause.apply(this_call), tuple);
        Ok(logic("Raised").apply(if keyword == "ensures" {
            calls.into_sigmas(claim.apply(Term::Local(tuple.saturating_add(1))))
        } else {
            calls.into_pis(claim)
        }))
    }

    /// A method's `total_if` or `allows`. Its receiver and its arguments are the variables after `this_call`.
    pub(crate) fn guarantee(
        &self,
        terms: &mut Terms<'a>,
        keyword: &str,
        this_call: usize,
    ) -> Result<Term, Error> {
        let clause = self.cite(terms, keyword)?.apply(Term::Local(this_call));
        Ok(self.at_values(clause, this_call.saturating_add(2)))
    }

    fn at_values(&self, mut clause: Term, tuple: usize) -> Term {
        let has_location = takes_location(self.function.item().get());
        let count = parameter_count(self.function).saturating_sub(has_location as usize);
        for index in 0..count {
            clause = clause.apply(field_of_tuple(Term::Local(tuple), index, count));
        }
        if has_location {
            clause = clause.apply(any_location());
        }
        clause
    }

    fn cite(&self, terms: &mut Terms<'a>, part: &str) -> Result<Term, Error> {
        let (own, mut at) = (terms.scope.own(), Arguments::none());
        if let Some((written, _, _)) = self.method {
            let witness = terms.scope.evaluate(written, &own)?;
            at = if matches!(self.function.owner(), OwnerRef::Impl(_)) {
                witness.arguments()
            } else {
                terms.scope.bound_of(&witness)?.1
            };
        }
        for ty in &self.arguments {
            at.values.push(terms.scope.evaluate(*ty, &own)?);
        }

        // A body whose levels weren't inferred has the logic's.
        let item = self.function.item();
        for index in at.levels.len()..item.generics().levels().len() {
            let level = match self.levels.get(index) {
                Some(it) => own.level(*it),
                None => Level::logic(),
            };
            at.levels.push(level);
        }
        let at = method_arguments(item, at);
        terms.cite(self.summary.library(), item, part, &at, Selection::Plain)
    }
}
