// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `spec` on a method or on `main`. A bound can hold only triples, and an impl or a program's claim only one.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use crate::clauses::Clauses;
use crate::terms::{boolean, call, lambdas, list, variable, word};
use crate::traits::no_guarantee;
use crate::{Error, Written};
use antt::{Factor, Location, Product, Snippet, Term};

/// Gives a `Method` the spec's triples in place of its clauses.
pub fn specified(clauses: &Clauses<'_>, method: Term, spec: syntax::Term<'_>) -> Result<Term, Error>
    panics_only_if { AnttMayPanic }
{
    let product = Product::new(spec.as_str());

    let (mut endings, mut rules) = (Vec::new(), Vec::new());
    for factor in &product.factors {
        let ends = match factor.head.as_str() {
            // A default body assumes its own bound, so it can't be proved to end.
            "total" if !clauses.signature.has_body() => word("Trivial"),
            "partial" => word("Never"),
            _ => return Err(Error::NoPlace),
        };

        // With this meaning for its first word, the text is a triple's parts, and has no other type.
        let as_rule = word("text_of").apply(variable("this-method"));
        let text = Term::let_in(
            &product.variable,
            word("no_ghosts"),
            text_of(clauses.written, spec, factor)?,
        );
        endings.push(ends);
        rules.push(Term::let_in(&factor.head, as_rule, text));
    }

    if rules.is_empty() {
        return Err(Error::NoPlace);
    }
    let body = call(
        word("with_rules"),
        vec![variable("this-method"), list(endings), list(rules)],
    );
    Ok(Term::let_in("this-method", method, body))
}

/// Whether a spec is one triple that leaves the thread's account alone.
pub fn is_one_rule(spec: syntax::Term<'_>) -> bool
    panics_only_if { AnttMayPanic }
{
    let product = Product::new(spec.as_str());
    matches!(product.factors.as_slice(), [only] if ["partial", "total", "total_if"].contains(&only.head.as_str()))
}

/// Such a spec as a rule. `as_rule` takes what `total_if` does.
pub fn rule_in(clauses: &Clauses<'_>, spec: syntax::Term<'_>, as_rule: Term) -> Result<Term, Error>
    panics_only_if { AnttMayPanic }
{
    let product = Product::new(spec.as_str());
    let factor = product.factors.first().ok_or(Error::NoPlace)?;
    let head = match factor.head.as_str() {
        "total" => as_rule.apply(no_guarantee(clauses.function, "Trivial")),
        "partial" => as_rule.apply(no_guarantee(clauses.function, "Never")),
        _ => as_rule,
    };

    let text = Term::let_in(
        &product.variable,
        word("no_ghosts"),
        text_of(clauses.written, spec, factor)?,
    );
    Ok(Term::let_in(&factor.head, head, text))
}

/// The `total_if` or `allows` of an impl's method with such a spec. antt checks that the rest is its trait's.
pub fn guarantee_in(
    clauses: &Clauses<'_>,
    method: Term,
    spec: syntax::Term<'_>,
    kind: &str,
) -> Result<Term, Error>
    panics_only_if { AnttMayPanic }
{
    let rule = rule_in(
        clauses,
        spec,
        word("rule_if").apply(variable("this-method")),
    )?;
    let same = || Term::lambda("_", word("refl"));
    let guarantee = call(
        word(&format!("specified-{kind}")),
        vec![
            variable("this-method"),
            rule,
            call(word("repeats"), vec![word("refl"), same(), same()]),
        ],
    );
    Ok(Term::let_in("this-method", method, guarantee))
}

/// What `main`'s spec claims: whether it ends, whether it never panics, its IO, and what holds at its end.
pub fn claim_of_main(written: Written<'_>, spec: syntax::Term<'_>) -> Result<Vec<Term>, Error>
    panics_only_if { AnttMayPanic }
{
    let product = Product::new(spec.as_str());
    let [triple] = product.factors.as_slice() else {
        return Err(Error::NoPlace);
    };
    let is_total = match triple.head.as_str() {
        "total" => true,
        "partial" => false,
        _ => return Err(Error::NoPlace),
    };

    let panics = Term::project(main_rule(written, spec, &product, triple)?, "allows").apply(word(
        "no_call",
    ));
    let never_panics = Term::LetInstance(
        Box::new(word("is_false")),
        Box::new(word("whether_not").apply(panics)),
    );

    let promise = vec![
        main_rule(written, spec, &product, triple)?,
        word("requires_nothing"),
    ];
    let at_the_end = lambdas(
        &["status", "_"],
        variable("promise").apply(variable("status")),
    );

    let promised = Term::let_in(
        "promise",
        call(word("promise_of_main"), promise),
        at_the_end,
    );

    // A spec can't name the program's inputs.
    Ok(vec![
        boolean(is_total),
        Term::LetInstance(Box::new(word("is_true")), Box::new(never_panics)),
        Term::lambda("_", word("NoIo").at_levels(vec![antt::Level::number(0)])),
        Term::lambda("_", promised),
    ])
}

fn main_rule(
    written: Written<'_>,
    spec: syntax::Term<'_>,
    product: &Product,
    triple: &Factor,
) -> Result<Term, Error>
    panics_only_if { AnttMayPanic }
{
    let text = Term::let_in(
        &product.variable,
        word("no_call"),
        text_of(written, spec, triple)?,
    );
    Ok(Term::let_in(&triple.head, word("as_main_rule"), text))
}

/// An operator around a triple could rewrite its parts.
fn text_of(written: Written<'_>, spec: syntax::Term<'_>, factor: &Factor) -> Result<Term, Error>
    panics_only_if { AnttMayPanic }
{
    let whole = spec.as_str();
    if !antt::is_just_triples(whole) {
        return Err(Error::MoreThanTriple);
    }
    let Some(text) = whole.get(factor.start..factor.end) else {
        return Err(Error::NoPlace);
    };
    let before = &whole[..factor.start];
    let line = match before.rsplit_once("\n") {
        Some((_, line)) => line,
        None => before,
    };

    let location = Location::new(written.file, spec.span());
    let snippet = Snippet::new(text, line.chars().count(), location);
    Ok(written.seeing_constants(text, Term::Snippet(snippet.naming_level(written.level()))))
}
