// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The clauses that aren't plain facts about values: starred ones, rows and IO.
//!
//! They are stated under `λ D g.`, so besides a plain clause's names they have these:
//!
//! | Name | What it is |
//! |---|---|
//! | `T-source`, `T-name`, `T-decode` | A type's `SourceType`, and two of its fields. |
//! | `F-FnOnce-witness`, `this-declarations` | A bound's witness, and the program's declarations. |
//! | `F-FnOnce-call_once` | In rows, the `Callable` of a bound's method. |
//! | `x-source`, `result-source` | In rows, the `SourceType` of a parameter or of the result. An `ensures*` has the second. |
//! | `contracts.Job-source` | In a private function, any type's `SourceType`, before its arguments. |
//! | `D-name` | In a starred clause, the `Name` of a `D: DynDrop`. |
//! | `lifetime-a` | In a starred clause, `'a`. |
//! | `Self-source`, `Self-mir` | In an impl's starred clause, `Self`'s `SourceType` and its type in MIR. |
//! | `x-model`, `x-mir` | In a starred clause, a value's model and its MIR value. |
//! | `io.old`, `io.new`, `io.log` | In an IO clause, the function's own calls, and the program's. |
//!
//! In a starred clause a raw pointer is MIR's `Pointer`. No `&mut`'s last value is known there, so a
//! value that may hold one has only `x-model` and `x-mir`. A trait's method may
//! have starred clauses, which its impls inherit. Through a `dyn`, they lose any part that binds a name.

use crate::callable::{Constraint, constraints_of, guarantees_see_ghosts, method_arguments};
use crate::clauses::{named_clause, parameter_name, starred_clauses};
use crate::names::{Library, Named, logic, quote_index};
use crate::scope::{Form, Sort, Value, lifetime_name};
use crate::stating::{Stated, Written};
use crate::terms::{Binding, Selection, Terms};
use crate::{Error, Summary};
use antt::Term;
use types::{Access, FunctionRef, Head, HeadRef, LangItem, Owner};

/// How many variables `λ D g.` binds.
const OUTER: usize = 2;

/// Adds the starred clauses to a function's `Callable`, if it has any.
pub(crate) fn with_starred<'a>(
    written: &Written<'a>,
    function: FunctionRef<'a>,
    terms: &mut Terms<'a>,
    callable: Term,
) -> Result<Term, Error> {
    if starred_clauses(written.syntax, "requires").is_empty()
        && starred_clauses(written.syntax, "ensures").is_empty()
    {
        return Ok(callable);
    }

    Ok(
        logic("with_starred")
            .apply(callable)
            .apply(starred(written, function, terms)?),
    )
}

fn starred<'a>(
    written: &Written<'a>,
    function: FunctionRef<'a>,
    terms: &mut Terms<'a>,
) -> Result<Term, Error> {
    let pre = Term::lambda(
        "_",
        formula(written, function, terms, "requires", OUTER + 1)?,
    );
    let post = Term::lambda(
        "result-model",
        Term::lambda(
            "result-mir",
            formula(written, function, terms, "ensures", OUTER + 3)?,
        ),
    );
    Ok(
        Named::new()
            .with("pre", pre)
            .with("post", Term::lambda("_", post))
            .into_record(),
    )
}

/// Defines `f-rows` and `f-io-contract`, for a function that has such clauses. A trait's
/// method also gets `f-starred`, which its bounds and its impls cite.
pub(crate) fn define_others<'a>(
    written: &Written<'a>,
    function: FunctionRef<'a>,
    terms: &mut Terms<'a>,
    summary: &Summary,
    stated: &mut Stated,
) -> Result<(), Error> {
    let library = summary.library();
    let contract = || library.cite(written.item.path(), "contract");
    let under_generics = |body: Term| Term::lambda("this-declarations", Term::lambda("_", body));
    terms.binding = Binding::Record(1);

    if summary.has_starred
        && let Owner::Trait(..) = function.get().owner()
    {
        let binders = Named::new()
            .with("this-declarations", logic("Declarations"))
            .with("_", library.cite(written.item.path(), "Generics"));
        let ghosts = terms.cite(
            library,
            function.item(),
            "Ghosts",
            &terms.scope.own(),
            Selection::Plain,
        )?;
        written.define(
            stated,
            library,
            "starred",
            binders,
            logic("StarredOver").apply(ghosts),
            starred(written, function, terms)?,
        );
    }

    if let Some(text) = named_clause(written.syntax, "spec", "rows") {
        let mut names = generic_names(terms);
        add_sources(written, function, terms, &mut names)?;
        add_callables(written, terms, &mut names)?;
        let rows = names.into_lets(with_declarations(written.snippet(text)));
        written.define(
            stated,
            library,
            "rows",
            Named::new(),
            logic("GenericRows").apply(contract()),
            under_generics(rows),
        );
    }

    if summary.has_io {
        let callable = under_generics(Term::lambda(
            "_",
            callable_with_io(written, function, terms, library)?,
        ));
        written.define(
            stated,
            library,
            "io-contract",
            Named::new(),
            logic("FunctionContract"),
            logic("with_io").apply(contract()).apply(callable),
        );
    }
    Ok(())
}

/// The starred clauses of one keyword. The first variable after `λ D g.` is the call's `Arguments`.
fn formula<'a>(
    written: &Written<'a>,
    function: FunctionRef<'a>,
    terms: &mut Terms<'a>,
    keyword: &str,
    depth: usize,
) -> Result<Term, Error> {
    let clauses = starred_clauses(written.syntax, keyword);
    let [earlier @ .., last] = clauses.as_slice() else {
        return Ok(logic("ftrue"));
    };

    let mut all = written.snippet(*last);
    for clause in earlier.iter().rev() {
        all = logic("◌⋆◌").apply(written.snippet(*clause)).apply(all);
    }

    let mut names = generic_names(terms);
    add_members(written, function, terms, &mut names)?;
    add_call_names(written, terms, &mut names, depth)?;
    for slot in &terms.scope.slots_of(Sort::AnyDyn) {
        let own = terms.scope.own();
        let object = terms.scope.follow(&slot.path, &own)?;
        names.push(
            &slot.name.replace("-dyn", "-name"),
            Term::project(terms.source(&object)?, "name"),
        );
    }
    if let Some(self_type) = terms.self_type()? {
        names.push("Self-source", terms.source(&self_type)?);
        names.push("Self-mir", terms.concrete(&self_type)?);
    }
    add_values(written, function, terms, &mut names, keyword == "ensures")?;
    Ok(names.into_lets(with_declarations(all)))
}

fn with_declarations(body: Term) -> Term {
    Term::LetInstance(Box::new(Term::Local(0)), Box::new(body))
}

pub(crate) fn generic_names(terms: &Terms<'_>) -> Named {
    let mut names = Named::new();
    for slot in terms.scope.slots() {
        let binder = terms.binder_of(slot, Selection::Plain);
        if slot.sort == Sort::Type {
            names.push(&binder, Term::project(terms.variable(slot), "Value"));
            names.push(&format!("{}-source", slot.name), terms.variable(slot));
            for field in ["name", "decode"] {
                names.push(
                    &format!("{}-{field}", slot.name),
                    Term::project(terms.variable(slot), field),
                );
            }
        } else if slot.sort != Sort::Lifetime && Selection::All.has(slot.sort) {
            names.push(&binder, terms.variable(slot));
        }
    }
    names
}

/// In a trait, its ghost members by their own names.
fn add_members<'a>(
    written: &Written<'a>,
    function: FunctionRef<'a>,
    terms: &mut Terms<'a>,
    names: &mut Named,
) -> Result<(), Error> {
    if let Owner::Trait(owner, _) = function.get().owner()
        && let Some(witness) = terms.scope.own().values.last().cloned()
    {
        for member in &written.summaries.required(owner)?.ghosts {
            let name = member.name.as_str();
            names.push(name, Term::project(terms.members(&witness)?, name));
        }
    }
    Ok(())
}

/// The lifetimes and the ghost parameters.
fn add_call_names(
    written: &Written<'_>,
    terms: &mut Terms<'_>,
    names: &mut Named,
    depth: usize,
) -> Result<(), Error> {
    terms.regions = (depth.saturating_add(names.len()), 0);
    names.push("_", logic("regions_of").apply(Term::Local(OUTER)));

    for (index, region) in terms.scope.own().regions.iter().enumerate() {
        names.push(
            &lifetime_name(written.item, index),
            terms.lifetime(*region)?,
        );
    }

    for parameter in &written.summaries.required(written.item.id())?.ghosts {
        let name = parameter.name.as_str();
        names.push(
            name,
            Term::project(
                crate::names::lowered(logic("ghosts_of").apply(Term::Local(OUTER))),
                name,
            ),
        );
    }
    Ok(())
}

fn add_values<'a>(
    written: &Written<'a>,
    function: FunctionRef<'a>,
    terms: &mut Terms<'a>,
    names: &mut Named,
    has_result: bool,
) -> Result<(), Error> {
    let (result_type, parameters) = terms.split_signature(function, &terms.scope.own())?;

    let mut position = 0;
    for parameter in parameters {
        let name = parameter_name(written.syntax, function, position as usize)?;
        let part = |getter: &str| {
            logic(getter)
                .apply(Term::Local(OUTER))
                .apply(quote_index(position))
        };

        names.push(&format!("{name}-model"), part("model_at"));
        names.push(&format!("{name}-mir"), part("mir_at"));
        names.push(
            name,
            starred_value(terms, &parameter, part("model_at"), part("mir_at"))?,
        );
        position = position.saturating_add(1);
    }

    if has_result {
        names.push("result-source", terms.source(&result_type)?);
        names.push(
            "result",
            starred_value(
                terms,
                &result_type,
                Term::Local(OUTER + 1),
                Term::Local(OUTER + 2),
            )?,
        );
    }
    Ok(())
}

fn starred_value<'a>(
    terms: &mut Terms<'a>,
    ty: &Value<'a>,
    model: Term,
    mir: Term,
) -> Result<Term, Error> {
    let is_pointer = match ty.form() {
        Form::Other(HeadRef::Named(it)) => it.item().lang() == Some(LangItem::NonNull),
        form => matches!(form, Form::Other(HeadRef::Plain(Head::Pointer { .. }))),
    };
    if is_pointer {
        return Ok(logic("pointer_of").apply(mir));
    }
    if may_hold_mut(ty) {
        return Ok(logic("large"));
    }
    Ok(
        Term::project(terms.source(ty)?, "decode")
            .apply(logic("no_ends"))
            .apply(model),
    )
}

/// Any type with a lifetime counts, unless it is a `&`.
fn may_hold_mut(ty: &Value<'_>) -> bool {
    let mut walk = ty.within();
    while let Some(ty) = walk.next() {
        let is_shared = match ty.form() {
            Form::Other(HeadRef::Named(it)) => it.item().lang() == Some(LangItem::RefSlice),
            form => matches!(form, Form::Reference(Access::Shared, _)),
        };
        if !is_shared && !ty.regions().is_empty() {
            return true;
        }
    }
    false
}

/// Rows have no call's lifetimes, so those are static here.
fn add_sources<'a>(
    written: &Written<'a>,
    function: FunctionRef<'a>,
    terms: &mut Terms<'a>,
    names: &mut Named,
) -> Result<(), Error> {
    terms.regions = (OUTER.saturating_add(names.len()), 0);
    names.push("_", logic("no_regions"));

    let (result_type, parameters) = terms.split_signature(function, &terms.scope.own())?;
    for (index, parameter) in parameters.iter().enumerate() {
        names.push(
            &format!(
                "{}-source",
                parameter_name(written.syntax, function, index)?
            ),
            terms.source(parameter)?,
        );
    }
    names.push("result-source", terms.source(&result_type)?);
    Ok(())
}

fn add_callables(
    written: &Written<'_>,
    terms: &mut Terms<'_>,
    names: &mut Named,
) -> Result<(), Error> {
    for constraint in constraints_of(terms)? {
        let Constraint::Method(witness, _, method) = constraint else {
            continue;
        };

        let (_, at) = terms.scope.bound_of(&witness)?;
        let name = format!("{}-{}", terms.bound_name(&witness)?, method.item().name());

        let depth = OUTER.saturating_add(names.len());
        names.push(
            &name,
            terms.callable(
                written.summaries,
                method,
                &method_arguments(method.item(), at),
                depth,
            )?,
        );
    }
    Ok(())
}

/// The plain clauses and the IO clauses together. The first variable after `λ D g.` is what the whole
/// program allows.
fn callable_with_io<'a>(
    written: &Written<'a>,
    function: FunctionRef<'a>,
    terms: &mut Terms<'a>,
    library: Library,
) -> Result<Term, Error> {
    let own = terms.scope.own();
    let (ghosts, mut clauses) = (OUTER + 2, Named::new());

    let (this_call, later) = (|| Term::Local(OUTER + 4), || Term::Local(OUTER + 5));
    clauses.push("requires", io_clause(terms, library, "requires")?);
    clauses.push(
        "always",
        Term::lambda(
            "_",
            Term::lambda(
                "_",
                io_clause(terms, library, "always")?
                    .apply(later())
                    .apply(this_call()),
            ),
        ),
    );
    clauses.push(
        "ensures",
        Term::lambda(
            "_",
            Term::lambda(
                "_",
                io_clause(terms, library, "ensures")?
                    .apply(later())
                    .apply(this_call()),
            ),
        ),
    );
    for keyword in ["total_if", "allows"] {
        let clause = terms.cite(library, function.item(), keyword, &own, Selection::Plain)?;
        clauses.push(
            keyword,
            if guarantees_see_ghosts(written.summaries, function)? {
                clause.apply(Term::Local(ghosts))
            } else {
                clause
            },
        );
    }

    let head = logic("callable_with_io").apply(Term::Local(OUTER));
    let signature = terms.apply_to_signature(head, library, function, &own, OUTER + 1)?;
    Ok(signature.apply(Term::lambda(
        "_",
        Term::lambda("_", Term::lambda("_", clauses.into_record())),
    )))
}

/// One of the function's own, at its ghost parameters and the events before the call.
fn io_clause(terms: &mut Terms<'_>, library: Library, keyword: &str) -> Result<Term, Error> {
    let (item, own) = (terms.item, terms.scope.own());
    let clause = terms.cite(
        library,
        item,
        &format!("io-{keyword}"),
        &own,
        Selection::Plain,
    )?;
    Ok(
        clause
            .apply(Term::Local(OUTER + 2))
            .apply(Term::Local(OUTER + 3)),
    )
}
