// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `spec` of one triple that names a function's other clauses. It says when the function ends, and what it does.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use crate::Error;
use crate::clauses::{Clauses, LIMIT};
use crate::terms::{call, lambdas, variable, word};
use antt::{Form, Part, Term};
use base::ItemPath;
use types::Implementation;

/// The kind of `spec { λ run. partial allows requires run ensures }`, and of the same with `total` or `total_if ends`.
pub const BESIDE: &str = "spec beside clauses";

/// As the logic's `SpecText` takes them.
const WORDS: [&str; 8] = [
    "_",
    "bounds-end",
    "bounds-panic",
    "partial",
    "total",
    "total_if",
    "requires",
    "ensures",
];

pub fn names_clauses(text: &str) -> bool {
    syntax::antt_mentions(text.as_bytes(), "requires".as_bytes())
        && text.trim().ends_with("ensures")
}

/// The spec, as a function of its words.
pub fn of_words(spec: Term) -> Term {
    lambdas(&WORDS, spec)
}

/// The guarantee `total_if` or `allows`, for parameters with these `values`. `spec` takes the ghosts, and then the words.
pub fn read_spec(kind: &str, values: Term, spec: Term) -> Term {
    let reader = if kind == "total_if" {
        "spec-total_if"
    } else {
        "spec-allows"
    };
    word(reader).apply(values).apply(spec)
}

/// The spec that a function's marks stand for, with its crate's. Each condition ignores its parameters.
pub fn spec_of_marks(is_total: bool, never_panics: bool, parameters: &[&str]) -> Term {
    let of_call = |name: &str| variable(name).apply(variable("this-call"));
    let head = if is_total {
        variable("total_if").apply(at_any_arguments(parameters, of_call("bounds-end")))
    } else {
        variable("partial")
    };
    let allows = if never_panics {
        word("panics_only_if").apply(of_call("bounds-panic"))
    } else {
        word("any_effects")
    };

    let parts = vec![
        at_any_arguments(parameters, allows),
        variable("requires"),
        variable("run"),
        variable("ensures"),
    ];
    Term::lambda("run", call(head, parts))
}

fn at_any_arguments(parameters: &[&str], mut claim: Term) -> Term {
    for _ in parameters {
        claim = Term::lambda("_", claim);
    }
    Term::lambda("this-call", claim)
}

/// Whether the function may have such a spec. It needs an ordinary body, and no mark or clause that says the same.
pub fn may_stand_beside(clauses: &Clauses<'_>) -> bool {
    let written = clauses.written;
    let is_written_drop = written.item.name() == "drop"
        && !matches!(clauses.signature.implementation(), Implementation::Derived);

    let is_said_twice = written.has_mark("total")
        || written.has_mark("never_panics")
        || written.has_mark("partial")
        || clauses.has(&[
            "total_if",
            "panics_only_if",
            "spec",
            "spec rows",
            "spec defaults",
            LIMIT,
        ]);
    let is_special = !clauses.signature.has_body()
        || clauses.signature.is_asm()
        || clauses.is_async()
        || clauses.is_of_trait()
        || clauses.is_of_drop() && !is_written_drop;
    !is_said_twice && !is_special
}

/// Whether `main` or an impl of a generic method is total, and whether it never panics.
/// A spec that no mark stands for is an error.
pub fn marks_of(clauses: &Clauses<'_>) -> Result<(bool, bool), Error>
    panics_only_if { AnttMayPanic }
{
    for (kind, clause) in &clauses.all {
        if kind.as_str() == BESIDE {
            let nodes = antt::parse(clause.text().as_str());
            return marks_in(
                Part::whole(nodes.as_slice()).body().0,
                clauses.parameters.len(),
            )
            .ok_or(Error::NoPlace);
        }
    }
    Ok((clauses.written.is_total(), clauses.written.never_panics()))
}

/// `body`, once antt has checked that any such spec of `main` says just what these marks do.
pub fn with_reading_checked(
    clauses: &Clauses<'_>,
    is_total: bool,
    never_panics: bool,
    mut body: Term,
) -> Term {
    for (kind, meaning) in [("total_if", "ends_if"), ("allows", "allowed_by")] {
        let Some((_, text)) = clauses.texts(BESIDE).pop() else {
            return body;
        };
        let said = |spec: Term| {
            let guarantee = read_spec(kind, word("nil"), Term::lambda("_", of_words(spec)));
            call(
                word(meaning),
                vec![word("Trivial"), word("nil"), word("nil"), guarantee, word("no_ghosts")],
            )
        };
        let same = Term::global(&ItemPath::root("std").child("Path"), "◌≡◌")
            .apply(said(text))
            .apply(said(spec_of_marks(is_total, never_panics, &[])));

        // `read_spec` takes a type and then a function into it, so this checks `refl` against the equation.
        let checked = call(
            word("read_spec"),
            vec![word("nil"), same, lambdas(&["_", "_"], word("refl"))],
        );
        body = Term::let_in("_", checked, body);
    }
    body
}

fn marks_in(triple: Part<'_>, parameters: usize) -> Option<(bool, bool)> {
    let Form::Applied(head, arguments) = triple.form() else {
        return None;
    };
    let (is_total, allows) = match arguments.as_slice() {
        [allows, _, _, _] if head == "partial" => (false, *allows),
        [ends, allows, _, _, _] if head == "total_if" => {
            if !is_of_this_call(under_binders(*ends, parameters)?, "bounds-end") {
                return None;
            }
            (true, *allows)
        }
        _ => return None,
    };

    let limit = under_binders(allows, parameters)?;
    if !is_total && limit.is_name("any_effects") {
        Some((false, false))
    } else if is_of_this_call(only_argument(limit, "panics_only_if")?, "bounds-panic") {
        Some((is_total, true))
    } else {
        None
    }
}

/// A condition's body, if it binds just the call and the parameters.
fn under_binders<'a>(condition: Part<'a>, parameters: usize) -> Option<Part<'a>> {
    let (body, count) = condition.body();
    if count == parameters.saturating_add(1) {
        Some(body)
    } else {
        None
    }
}

/// An operator that is a word parses as more arguments.
fn only_argument<'a>(part: Part<'a>, name: &str) -> Option<Part<'a>> {
    match part.head() {
        Some((_, 1)) => part.argument_of(name),
        _ => None,
    }
}

/// The call is bound just inside the run.
fn is_of_this_call(part: Part<'_>, name: &str) -> bool {
    match only_argument(part, name) {
        Some(argument) => matches!(argument.form(), Form::Variable(1)),
        None => false,
    }
}

/// The triple's limit, if the text is that triple and no more. An operator around it could drop a part.
pub fn limit_in(text: &str) -> Option<String>
    panics_only_if { AnttMayPanic }
{
    let (mut ends, mut limits) = (String::new(), Vec::new());
    for condition in &antt::arguments(text, "total_if", 0) {
        ends = grouped(condition.as_str());
    }
    for (head, index) in [("partial", 0), ("total", 0), ("total_if", 1)] {
        for limit in antt::arguments(text, head, index) {
            limits.push((head, limit));
        }
    }

    let (head, limit) = limits.pop()?;
    let allows = grouped(limit.as_str());
    if limits.is_empty() && packed(text) == format!("λrun.{head}{ends}{allows}requiresrunensures") {
        Some(limit)
    } else {
        None
    }
}

/// Whether a limit bans nothing but panics. An allowance would replace any other ban.
pub fn limits_only_panics(limit: &str) -> bool
    panics_only_if { AnttMayPanic }
{
    let whole = grouped(limit);
    let Some((binders, body)) = whole.as_str().split_once(".") else {
        return false;
    };
    if !binders.starts_with("(λ") {
        return false;
    }
    match antt::arguments(limit, "panics_only_if", 0).as_slice() {
        [cause] => body == format!("panics_only_if{})", grouped(cause.as_str())).as_str()
            || body == format!("panics_only_if{})", packed(cause.as_str())).as_str(),
        _ => body == "any_effects)"
            && syntax::antt_mentions(limit.as_bytes(), "any_effects".as_bytes()),
    }
}

pub fn packed(text: &str) -> String {
    text.replace(" ", "").as_str().replace("\n", "")
}

fn grouped(argument: &str) -> String {
    let text = packed(argument);
    if text.as_str().starts_with("(") {
        text
    } else {
        format!("({text})")
    }
}
