// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The clauses that aren't plain facts about values: starred ones, rows and IO.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use crate::Error;
use crate::clauses::Clauses;
use crate::futures::promises;
use crate::generics::Generics;
use crate::terms::{call, lambdas, lets, record, variable, word};
use crate::values::{Arguments, Node};
use antt::Term;
use types::{Access, Head, HeadRef, LangItem, Owner, ParameterRef, TypeRef};
use walk::Preorder;

/// The last fields of the logic's `Clauses`.
pub fn describe<'a>(
    generics: &mut Generics<'a>,
    clauses: &Clauses<'a>,
) -> Result<Vec<(&'static str, Term)>, Error>
    panics_only_if { AnttMayPanic }
{
    let some = |term: Term| word("some").apply(term);
    Ok(vec![
        (
            "rows",
            if clauses.has(&["spec rows"]) {
                some(rows(generics, clauses)?)
            } else {
                word("none")
            }
        ),
        (
            "io",
            if clauses.has_io() {
                some(io(clauses))
            } else {
                word("none")
            }
        ),
        (
            "spec",
            if clauses.has(&["spec"]) && !clauses.is_of_trait() && clauses.method_rule().is_none() {
                some(of_runs(generics, clauses))
            } else {
                word("none")
            }
        ),
        (
            "promises",
            if let Some(future) = clauses.function.future() {
                some(promises(generics, clauses, future)?)
            } else {
                word("none")
            }
        ),
    ])
}

/// An IO clause, in which `io` has the events so far.
pub fn with_io(events: &str, arguments: Vec<Term>, clause: Term) -> Term {
    Term::let_in("io", call(word(events), arguments), clause)
}

fn io(clauses: &Clauses<'_>) -> Term {
    let both = |plain: &str, with_events: &str| {
        word("Raised").apply(call(
            word("Both"),
            vec![clauses.all_of(plain), clauses.all_of(with_events)],
        ))
    };
    let events = || vec![variable("io-old"), variable("io-later")];
    let later = |clause: Term| lambdas(&["io-old", "io-later"], clauses.of_arguments(clause));
    let always = Term::lambda("io", clauses.all_of("always io"));

    let before = with_io(
        "io_before",
        vec![variable("io-old")],
        clauses.of_arguments(both("requires", "requires io")),
    );
    clauses.of_ghosts(record(vec![
        ("requires", Term::lambda("io-old", before)),
        (
            "always",
            later(word("Raised").apply(call(word("after_step"), events()).apply(always)))
        ),
        (
            "ensures",
            later(Term::lambda(
                "result",
                with_io("io_after", events(), both("ensures", "ensures io"))
            ))
        ),
    ]))
}

/// The starred clauses, if there are any. `at` has the arguments of the function that they are on.
pub fn starred<'a>(
    generics: &mut Generics<'a>,
    clauses: &Clauses<'a>,
    at: &Arguments<'a>,
) -> Result<Term, Error> {
    if !clauses.has(&["requires*", "ensures*"]) {
        return Ok(word("none"));
    }

    let after = Term::let_in(
        "result",
        starred_value(generics, "result", clauses.result_type, at)?,
        separately(clauses, "ensures*"),
    );
    let written = generics.values.written_type(clauses.result_type, at)?;
    let after = Term::let_in(
        "result-source",
        source(generics.with_witnesses_again(written)),
        after,
    );

    let pre = Term::lambda(
        "these-arguments",
        at_a_call(generics, clauses, at, separately(clauses, "requires*"))?,
    );
    let post = lambdas(
        &["these-arguments", "result-model", "result-mir"],
        at_a_call(generics, clauses, at, after)?,
    );
    Ok(word("some").apply(Term::lambda("this-context", record(vec![("pre", pre), ("post", post)]))))
}

fn separately(clauses: &Clauses<'_>, kind: &str) -> Term {
    let mut texts = clauses.texts(kind);
    let mut all = texts.pop().map_or(word("ftrue"), |(_, text)| text);
    while let Some((_, text)) = texts.pop() {
        all = call(word("◌⋆◌"), vec![text, all]);
    }
    all
}

/// Puts a call's lifetimes, ghost parameters and arguments in scope. Each argument is also a model and a MIR value.
fn at_a_call<'a>(
    generics: &mut Generics<'a>,
    clauses: &Clauses<'a>,
    at: &Arguments<'a>,
    formula: Term,
) -> Result<Term, Error> {
    let of_call = |getter: &str| word(getter).apply(variable("these-arguments"));

    let mut names = Vec::new();
    if let Owner::Impl(_) = clauses.signature.owner() {
        names.push((String::from("Self-source"), source(variable("Self-type"))));
        names.push((
            String::from("Self-mir"),
            call(
                word("mir_of"),
                vec![variable("Self-type"), variable("this-context")],
            ),
        ));
    }
    for (index, (name, ty)) in clauses
        .parameters
        .iter()
        .zip(clauses.parameter_types.iter())
        .enumerate()
    {
        names.push((
            format!("{name}-model"),
            of_call("model_at").apply(Term::Number(index as u64)),
        ));
        names.push((
            format!("{name}-mir"),
            of_call("mir_at").apply(Term::Number(index as u64)),
        ));
        names.push((String::from(*name), starred_value(generics, name, *ty, at)?));
    }

    let inside = Term::let_in(
        "these-ghosts",
        of_call("ghosts_of"),
        clauses.with_ghosts(lets(names, formula)),
    );
    Ok(Term::let_in(
        "this-context",
        call(
            word("at_regions"),
            vec![variable("this-context"), of_call("regions_of")],
        ),
        generics.in_context_of(clauses.written.item, at, inside),
    ))
}

/// In a starred clause a raw pointer is MIR's. No `&mut`'s last value is known, so the name of a value
/// that may hold one stands for a placeholder with no fields.
fn starred_value<'a>(
    generics: &mut Generics<'a>,
    name: &str,
    ty: TypeRef<'a>,
    at: &Arguments<'a>,
) -> Result<Term, Error> {
    let is_pointer = match ty.head_ref() {
        HeadRef::Named(it) => it.item().lang() == Some(LangItem::NonNull),
        head => matches!(head.get(), Head::Pointer { .. }),
    };
    if is_pointer {
        return Ok(word("pointer_of").apply(variable(&format!("{name}-mir"))));
    }
    if may_hold_mut(ty) {
        return Ok(word("large"));
    }
    let written = generics.values.written_type(ty, at)?;
    Ok(decoded(
        generics.with_witnesses_again(written),
        word("no_ends"),
        variable(&format!("{name}-model")),
    ))
}

/// Any type with a lifetime counts, unless it is a `&`.
fn may_hold_mut(root: TypeRef<'_>) -> bool {
    let mut walk = Preorder::new(root);
    while let Some(ty) = walk.next() {
        let is_shared = match ty.head_ref() {
            HeadRef::Named(it) => it.item().lang() == Some(LangItem::RefSlice),
            head => head.get() == Head::Reference(Access::Shared),
        };
        if !is_shared && !ty.lifetimes().is_empty() {
            return true;
        }
        for child in ty.children() {
            walk.push(child);
        }
    }
    false
}

/// A `spec` is read in any resources and setting.
fn of_runs(generics: &Generics<'_>, clauses: &Clauses<'_>) -> Term {
    let mut body = generics.in_context(clauses.all_of("spec"));
    body = Term::LetInstance(Box::new(variable("this-setting")), Box::new(body));
    body = Term::LetInstance(Box::new(variable("these-resources")), Box::new(body));
    lambdas(&["this-context", "these-resources", "this-setting"], body)
}

/// Rows see each parameter's type, and the `Callable` of each method of a declared bound.
fn rows<'a>(generics: &mut Generics<'a>, clauses: &Clauses<'a>) -> Result<Term, Error> {
    let (result_type, parameters) = (clauses.result_type, &clauses.parameter_types);

    let mut names = vec![(
        String::from("result-source"),
        source(generics.own_type(result_type)?)
    )];
    for (name, ty) in clauses.parameters.iter().zip(parameters.iter()) {
        names.push((format!("{name}-source"), source(generics.own_type(*ty)?)));
    }

    for (parameter, witness) in generics
        .item
        .parameters()
        .into_iter()
        .zip(generics.own.values.clone())
    {
        if let (ParameterRef::Witness(bound), Node::Bound(name, of, _)) = (
            parameter,
            generics.values.node(&witness),
        ) {
            let arguments = generics.values.arguments_of(bound.ty, &generics.own)?;
            for (index, it) in of.methods().iter().enumerate() {
                let method = call(
                    word("method_of"),
                    vec![
                        generics.values.of_trait(&arguments, &witness, "")?,
                        generics.values.members(&witness)?,
                        Term::Number(index as u64),
                    ],
                );
                let callable = call(
                    word("method_callable"),
                    vec![
                        variable("this-context"),
                        Term::Number(bound.binds as u64),
                        method,
                    ],
                );
                names.push((format!("{name}-{}", it.item().name()), callable));
            }
        }
    }
    Ok(Term::lambda(
        "this-context",
        lets(names, generics.in_context(clauses.all_of("spec rows"))),
    ))
}

fn source(ty: Term) -> Term {
    call(word("source_in"), vec![variable("this-context"), ty])
}

fn decoded(ty: Term, ends: Term, model: Term) -> Term {
    call(Term::project(source(ty), "decode"), vec![ends, model])
}
