// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure's `spec`, which is one triple. Its conditions bind a first name that stands for nothing, then
//! the closure's parameters, and in the last one the result.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use crate::Error;
use crate::clauses::name_of_pattern;
use crate::closures::account::part_of_triple;
use crate::closures::{Closure, field_of_tuple};
use crate::functions::specs::only_triple;
use crate::names::{Named, logic};
use crate::scope::Value;
use crate::stating::Written;
use crate::terms::Terms;
use antt::{Product, Term};
use limits::TUPLE_WIDTH;
use syntax::Parameter;

impl<'a> Closure<'a> {
    pub(crate) fn spec(&self) -> Option<syntax::Term<'a>> {
        for clause in self.clauses() {
            if clause.keyword().as_str() == "spec" && clause.name().is_none() {
                return Some(clause.text());
            }
        }
        None
    }

    pub(crate) fn has_total_spec(&self) -> bool
        panics_only_if { AnttMayPanic }
    {
        let Some(text) = self.spec() else {
            return false;
        };
        let product = Product::new(text.as_str());
        matches!(only_triple(&product), Some(triple) if triple.head.as_str() == "total")
    }
}

/// The part `keyword` of the triple, at the tuple of arguments in the variable `arguments`. `ensures` still
/// takes the result.
pub(super) fn part_of_spec<'a>(
    written: &Written<'_>,
    terms: &mut Terms<'a>,
    closure: Closure<'_>,
    keyword: &str,
    types: (&Value<'a>, &Value<'a>),
    arguments: usize,
) -> Result<Term, Error>
    panics_only_if { AnttMayPanic }
{
    let text = closure.spec().ok_or(Error::MisplacedSpec)?;
    if closure.clauses().len() > 1 {
        return Err(Error::SpecNotAlone);
    }
    if closure.binds_account() {
        // Its plain contract can't be called, and keeps only the limit.
        if keyword != "allows" {
            return Ok(logic("⊥"));
        }
        let skipped = Named::new().into_record();
        return part_of_triple(written, terms, closure, keyword, types, skipped, arguments);
    }
    check_binders(closure, text, 1)?;

    let product = Product::new(text.as_str());
    let triple = only_triple(&product).ok_or(Error::MisplacedSpec)?;
    if keyword == "total_if" {
        return Ok(logic(if triple.head.as_str() == "total" {
            "⊤"
        } else {
            "⊥"
        }));
    }

    let (tuple, result) = types;
    let condition = binders(terms, tuple)?.into_pis(Term::UniverseOfBody);
    let result = terms.value_type(result)?;
    let promise = binders(terms, tuple)?
        .with("_", result)
        .into_pis(Term::UniverseOfBody);
    let limit = binders(terms, tuple)?.into_pis(logic("SmallEffects"));
    let as_triple = logic("as_one_triple")
        .apply(condition)
        .apply(limit)
        .apply(promise);

    let text = Term::let_in(
        &product.variable,
        logic("no_call"),
        written.part_of(text, triple)?,
    );
    let part = Term::project(Term::let_in(&triple.head, as_triple, text), keyword);
    Ok(applied(part, tuple, arguments))
}

/// A condition, at the name that stands for nothing and at each field of the tuple in this variable.
pub(super) fn applied(condition: Term, tuple: &Value<'_>, arguments: usize) -> Term {
    let mut part = condition.apply(logic("no_call"));

    let count = fields_of(tuple).len();
    for index in 0..count {
        part = part.apply(field_of_tuple(Term::Local(arguments), index, count));
    }
    part
}

pub(super) fn binders<'a>(terms: &mut Terms<'a>, tuple: &Value<'a>) -> Result<Named, Error> {
    let mut binders = Named::new().with("_", logic("⊤"));
    for ty in &fields_of(tuple) {
        binders.push("_", terms.value_type(ty)?);
    }
    Ok(binders)
}

/// A tuple's fields as the source lists them.
fn fields_of<'a>(tuple: &Value<'a>) -> Vec<Value<'a>> {
    let (mut fields, mut row) = (Vec::new(), tuple.arguments().values);
    while row.len() > TUPLE_WIDTH
        && let Some(rest) = row.pop()
    {
        fields.append(&mut row);
        row = rest.arguments().values;
    }
    fields.append(&mut row);
    fields
}

/// A condition binds by position, so a parameter's name anywhere else would mislead. So would an
/// operator around the triple.
pub(super) fn check_binders(
    closure: Closure<'_>,
    text: syntax::Term<'_>,
    first: usize,
) -> Result<(), Error>
    panics_only_if { AnttMayPanic }
{
    if !antt::is_just_triples(text.as_str()) {
        return Err(Error::MoreThanTriple);
    }

    let parameters = closure.syntax.ok_or(Error::MisplacedSpec)?.parameters();
    for index in 0..parameters.len() {
        if let Parameter::Pattern { pattern, .. } = parameters.element(index)
            && name_of_pattern(pattern) != "_"
            && antt::binds_elsewhere(
                text.as_str(),
                name_of_pattern(pattern),
                index.saturating_add(first),
            )
        {
            return Err(Error::MisplacedBinder);
        }
    }

    if antt::binds_elsewhere(
        text.as_str(),
        "result",
        parameters.len().saturating_add(first),
    ) {
        return Err(Error::MisplacedBinder);
    }
    Ok(())
}
