// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure's clauses, which become the `pre` and `post` of its impls.
//!
//! They name its parameters, what it captures and its function's ghost parameters. A closure that uses
//! only `s.part` captures only that, as `s-part`. A capture by reference is a reference there, and in an
//! `FnMut`'s `ensures`, `after` is the record of captures after the call.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

pub(crate) mod account;
pub(crate) mod inferred;
pub(crate) mod kept;
pub(crate) mod paths;
mod spec;
pub(crate) mod unused;

use crate::clauses::{
    check_names_of_code, conjunction, name_of_pattern, raised_to, refuse_patterns,
};
use crate::functions::futures::impls_of;
use crate::names::{Named, logic};
use crate::opaque::is_opaque;
use crate::scope::{Form, Region, Value};
use crate::stating::Written;
use crate::terms::Terms;
use crate::{Error, Level};
use antt::Term;
use base::Name;
use kept::{kept_captures, with_kept};
use limits::TUPLE_WIDTH;
use paths::{is_uncalled_path, referent_of};
use spec::part_of_spec;
use syntax::{Clause, Parameter};
use types::{
    Access, DataRef, FunctionRef, Head, HeadRef, ItemRef, KindRef, LangItem, TraitRef, TypeRef,
};

#[derive(Clone, Copy)]
pub struct Closure<'a> {
    /// Its struct.
    pub ty: DataRef<'a>,
    /// A path that is used as a closure has none.
    pub syntax: Option<syntax::Closure<'a>>,
    /// An `async` block has this instead: its clauses and its body, as an `async fn` of its captures.
    pub function: Option<syntax::Item<'a>>,
    /// Where in the file its spans count from.
    pub origin: u32,
}

impl<'a> Closure<'a> {
    pub(crate) fn reads(&self, path: &str) -> bool {
        self.clauses().iter().any(|clause| crate::clauses::reads(clause.text().as_str(), path))
    }

    pub(crate) fn wordings(&self) -> Vec<crate::summary::Wording>
        panics_only_if { AnttMayPanic }
    {
        let mut all = crate::clauses::wordings(&self.clauses());
        if self.spec().is_some() {
            for part in ["requires", "ensures", "total_if"] {
                let text = format!("its spec's {part}");
                all.push(crate::summary::Wording::unparsed(part, &text));
            }
        }
        all
    }

    pub(crate) fn written_keywords(&self) -> Vec<Name> {
        let mut all = crate::clauses::written_keywords(&self.clauses());
        if self.spec().is_some() {
            for part in ["requires", "ensures", "total_if"] {
                all.push(Name::new(part));
            }
        }
        all
    }

    pub(crate) fn has_clause(&self, keyword: &str) -> bool {
        self.clauses()
            .iter()
            .any(|clause| clause.keyword().as_str() == keyword)
    }

    pub(crate) fn clauses(&self) -> Vec<Clause<'a>> {
        let mut clauses = crate::clauses::all_clauses(self.function);
        if let Some(source) = self.syntax {
            let written = source.clauses();
            for index in 0..written.len() {
                clauses.push(written.element(index));
            }
        }
        clauses
    }
}

/// The member `pre` or `post` of one of the `Fn` traits, at the closure's level. `depth` is how many
/// variables are in scope.
pub(crate) fn member<'a>(
    written: &Written<'a>,
    terms: &mut Terms<'a>,
    closure: Closure<'_>,
    witness: &Value<'a>,
    bound: (TraitRef<'_>, &[Level]),
    is_post: bool,
    depth: usize,
) -> Result<Term, Error>
    panics_only_if { AnttMayPanic }
{
    let (of, level) = bound;
    if let Some(cited) = inferred::member(written.summaries, terms, is_post)? {
        return Ok(cited);
    }
    let keyword = if is_post { "ensures" } else { "requires" };
    let has_after = of.item().lang() == Some(LangItem::FnMut);
    let kept = kept_captures(written.summaries, closure);

    let mut body = if closure.binds_account() {
        logic("Raised").apply(logic(if is_post { "⊤" } else { "⊥" }))
    } else if closure.spec().is_some() {
        let (_, at) = terms.scope.bound_of(witness)?;
        let tuple = at.values.get(1).ok_or(Error::MisplacedSpec)?;
        let result = terms.scope.part(witness, 1)?;
        let part = part_of_spec(
            written,
            terms,
            closure,
            keyword,
            (tuple, &result),
            depth.saturating_add(1),
        )?;
        logic("Raised").apply(if is_post {
            part.apply(Term::Innermost(if has_after { 1 } else { 0 }))
        } else {
            part
        })
    } else if let Some(referent) = &referent_of(written.summaries, written.item)?
        && referent.has(keyword)
    {
        referent.member(written.summaries, terms, keyword, depth.saturating_add(1))?
    } else if !is_post && is_uncalled_path(written.summaries, written.item) {
        logic("Raised").apply(logic("⊥"))
    } else if is_post && has_after && !kept.is_empty() {
        let clauses = clauses_of(closure, keyword)?;
        logic("Raised").apply(with_kept(written, &clauses, &kept, depth)?)
    } else {
        raised_to(level, written, &clauses_of(closure, keyword)?)?
    };

    if is_post {
        if has_after {
            body = Term::lambda("after", body);
        }
        body = Term::lambda("result", body);
    }

    let mut names = names_in_scope(written, terms, closure, depth, depth.saturating_add(1))?;
    if is_post && !closure.clauses().is_empty() {
        let result = terms.scope.part(witness, 1)?;
        names = names.then(result_members(terms, &result)?);
    }
    Ok(Term::lambda("_", Term::lambda("_", names.into_lets(body))))
}

/// If a closure gives a future, its `ensures` calls that type's members `result-Trait`.
fn result_members<'a>(terms: &mut Terms<'a>, output: &Value<'a>) -> Result<Named, Error> {
    let mut names = Named::new();
    let &Form::Other(HeadRef::Named(ty)) = output.form() else {
        return Ok(names);
    };
    if !is_opaque(ty.item().items().get(), ty.id()) {
        return Ok(names);
    }

    for owner in impls_of(ty) {
        let mut arguments = output.arguments();
        let count = owner.implementation.item().generics().lifetimes().len();
        arguments.regions.resize(count, Region::Static);

        let witness = terms.scope.witness_of(owner, arguments);
        names.push(
            &format!("result-{}", owner.bound.of.item().name()),
            terms.members(&witness)?,
        );
    }
    Ok(names)
}

/// Of a closure's methods, all but `drop` and `clone` do.
pub(crate) fn calls_closure(method: ItemRef<'_>) -> bool {
    ["call", "call_mut", "call_once"].contains(&method.name())
}

/// A closure's `total_if` or `panics_only_if`, if it has one and the item is a method that calls it. The
/// receiver and the arguments are the two variables after `this_call`.
pub(crate) fn guarantee<'a>(
    written: &Written<'a>,
    terms: &mut Terms<'a>,
    method: FunctionRef<'a>,
    keyword: &str,
    this_call: usize,
) -> Result<Option<Term>, Error>
    panics_only_if { AnttMayPanic }
{
    if let Some(referent) = &referent_of(written.summaries, written.item)?
        && referent.has(keyword)
    {
        return Ok(Some(referent.guarantee(terms, keyword, this_call)?));
    }

    let Some(closure) = written.closure.filter(|it| {
        (it.has_clause(keyword) || it.spec().is_some()) && calls_closure(written.item)
    })
    else {
        return Ok(None);
    };

    let claim = if closure.spec().is_some() {
        let own = terms.scope.own();
        let signature = terms.signature(method, &own)?;
        let [result, _, tuple] = signature.as_slice() else {
            return Err(Error::MisplacedSpec);
        };
        part_of_spec(
            written,
            terms,
            closure,
            keyword,
            (tuple, result),
            this_call.saturating_add(2),
        )?
    } else {
        let clauses = clauses_of(closure, keyword)?;
        if clauses.len() > 1 {
            return Err(Error::GuaranteeTwice);
        }
        conjunction(written, &clauses)?
    };

    let receiver = Term::Local(this_call.saturating_add(1));
    let captures = match written.item.name() {
        "call" => Term::project(receiver, "now"),
        "call_mut" => Term::project(receiver, "old"),
        _ => receiver,
    };

    let names = names_in_scope(
        written,
        terms,
        closure,
        this_call.saturating_add(3),
        this_call.saturating_add(2),
    )?;
    let whole = Term::let_in("_", captures, names.into_lets(claim));
    Ok(Some(if keyword == "allows" {
        logic("raised_effects").apply(whole)
    } else {
        whole
    }))
}

/// What the clauses of an `async` block's function can name, if its parameter is this variable.
pub(crate) fn names_in_block<'a>(
    written: &'a Written<'a>,
    terms: &Terms<'_>,
    captures: usize,
) -> Result<Named, Error> {
    let Some(block) = written
        .closure
        .filter(|_| written.item.name() == body::ASYNC_BLOCK_FUNCTION)
    else {
        return Ok(Named::new());
    };
    let (names, spellings) = captured_names(written, terms, block, captures);
    check_clauses(written, block, &spellings)?;
    Ok(names)
}

/// Its function's ghost parameters, and the fields of these two variables.
fn names_in_scope<'a>(
    written: &'a Written<'a>,
    terms: &Terms<'_>,
    closure: Closure<'a>,
    captures: usize,
    arguments: usize,
) -> Result<Named, Error>
    panics_only_if { AnttMayPanic }
{
    let (mut names, mut spellings) = captured_names(written, terms, closure, captures);

    // A spec's binder of such a name would be a parameter, though it reads as what is captured.
    if let Some(text) = closure.spec() {
        for name in &spellings {
            if antt::binds_elsewhere(text.as_str(), name, usize::MAX) {
                return Err(Error::MisplacedBinder);
            }
        }
    }

    if let Some(source) = closure.syntax {
        let parameters = source.parameters();
        for index in 0..parameters.len() {
            if let Parameter::Pattern { pattern, .. } = parameters.element(index) {
                names.push(
                    name_of_pattern(pattern),
                    field_of_tuple(Term::Local(arguments), index, parameters.len()),
                );
                spellings.push(name_of_pattern(pattern));
            }
        }
    }

    if closure.spec().is_some() {
        spellings.extend(crate::functions::specs::EFFECT_WORDS.iter().copied());
    }
    check_clauses(written, closure, &spellings)?;
    Ok(names)
}

/// The ghost parameters and the captures, and each word that they take.
fn captured_names<'a>(
    written: &'a Written<'a>,
    terms: &Terms<'_>,
    closure: Closure<'a>,
    captures: usize,
) -> (Named, Vec<&'a str>) {
    let (mut names, mut spellings) = (Named::new(), vec!["after"]);
    for parameter in written.outer_ghosts {
        names.push(
            parameter.name.as_str(),
            Term::project(
                crate::names::lowered(terms.outer_ghosts()),
                parameter.name.as_str(),
            ),
        );
        spellings.push(parameter.name.as_str());
    }

    // A variable's name is taken even if only parts of it are captured.
    let mut variables = Vec::new();
    for variant in closure.ty.get().variants() {
        for capture in variant.fields() {
            names.push(
                capture.name(),
                Term::project(Term::Local(captures), capture.name()),
            );

            let variable = capture
                .name()
                .split_once("-")
                .map_or(capture.name(), |(it, _)| it);
            if !variables.contains(&variable) {
                variables.push(variable);
                spellings.push(variable);
            }
        }
    }
    (names, spellings)
}

fn check_clauses(
    written: &Written<'_>,
    closure: Closure<'_>,
    spellings: &[&str],
) -> Result<(), Error> {
    if !closure.clauses().is_empty() {
        check_names_of_code(spellings)?;
        if let Some(syntax) = closure.syntax {
            refuse_patterns(syntax.parameters(), syntax::Origin::Source)?;
        }
        if hides_a_field(closure, written.item) {
            return Err(Error::CaptureHidesField);
        }
    }
    Ok(())
}

/// The source doesn't show that a capture is a reference, so `w.now` could be meant as `w`'s own field.
fn hides_a_field(closure: Closure<'_>, item: ItemRef<'_>) -> bool {
    let (mut names, mut arguments) = (Vec::new(), Vec::new());
    for variant in closure.ty.get().variants() {
        for capture in variant.fields() {
            names.push(capture.name());
        }
    }
    if let KindRef::Impl(implementation) = &item.kind() {
        for argument in implementation.self_ty().children() {
            arguments.push(argument);
        }
    } else if let KindRef::Function(function) = &item.kind()
        && closure.function.is_some()
        && let Some(captures) = function.signature().parameters().next()
    {
        arguments.extend(captures.children());
    }

    // The captures' types are the closure's last arguments.
    while let (Some(name), Some(ty)) = (names.pop(), arguments.pop()) {
        for (access, field) in [
            (Access::Shared, "now"),
            (Access::Unique, "old"),
            (Access::Unique, "new"),
        ] {
            if ty.head() == Head::Reference(access)
                && points_to_field(ty, field)
                && (closure.reads(&format!("{name}.{field}"))
                    || closure.reads(&format!("after.{name}.{field}")))
            {
                return true;
            }
        }
    }
    false
}

fn points_to_field(reference: TypeRef<'_>, name: &str) -> bool {
    if let Some(value) = reference.only_child()
        && let HeadRef::Named(it) = &value.head_ref()
    {
        for variant in it.get().variants() {
            for field in variant.fields() {
                if field.name() == name {
                    return true;
                }
            }
        }
    }
    false
}

fn clauses_of<'a>(closure: Closure<'a>, keyword: &str) -> Result<Vec<Clause<'a>>, Error> {
    let mut found = Vec::new();
    for clause in closure.clauses() {
        let is_special = match clause.name() {
            Some(name) => name.as_str() == "io",
            None => false,
        };
        if is_special
            || clause.has_star()
            || !["requires", "ensures", "total_if", "panics_only_if"].contains(
                &clause.keyword().as_str(),
            )
        {
            return Err(Error::UnknownClause);
        }
        if clause.keyword().as_str() == keyword {
            found.push(clause);
        }
    }
    Ok(found)
}

/// A long tuple keeps its later fields in inner tuples.
fn field_of_tuple(mut tuple: Term, mut index: usize, mut count: usize) -> Term {
    let (mut path, with_rest) = (Vec::new(), TUPLE_WIDTH + 1);
    while index >= TUPLE_WIDTH {
        path.append(&mut crate::tuple_path(TUPLE_WIDTH, with_rest));
        (index, count) = (index - TUPLE_WIDTH, count.saturating_sub(TUPLE_WIDTH));
    }
    path.append(&mut crate::tuple_path(index, count.min(with_rest)));
    for field in &path {
        tuple = Term::project(tuple, field);
    }
    tuple
}
