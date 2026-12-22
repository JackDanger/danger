// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds a function's spec and the triples among its conjuncts, and checks where it stands.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use crate::callable::parameter_count;
use crate::clauses::{all_clauses, is_beside, is_limit, parameter_name};
use crate::stating::Written;
use crate::{Conjuncts, Error, Ghost, Summary};
use antt::{Factor, Product};
use base::Name;
use types::{FunctionRef, OwnerRef, Signature};

pub(crate) fn spec_of<'a>(item: Option<syntax::Item<'a>>) -> Option<syntax::Term<'a>> {
    for clause in all_clauses(item) {
        if clause.keyword().as_str() == "spec"
            && clause.name().is_none()
            && !is_limit(&clause)
            && !is_beside(&clause)
        {
            return Some(clause.text());
        }
    }
    None
}

pub(crate) fn is_triple(factor: &Factor) -> bool {
    is_plain_triple(factor) || binds_account(factor) || is_of_guard(factor)
}

fn is_plain_triple(factor: &Factor) -> bool {
    ["partial", "total", "total_if"].contains(&factor.head.as_str())
}

/// An impl's method may repeat its trait's contract as one triple, to say when it ends and what it does.
pub(crate) fn limits_method(function: FunctionRef<'_>, text: syntax::Term<'_>) -> bool
    panics_only_if { AnttMayPanic }
{
    let product = Product::new(text.as_str());
    matches!(function.owner(), OwnerRef::Impl(owner) if owner.with_trait().is_some())
        && matches!(product.factors.as_slice(), [only] if is_plain_triple(only))
}

pub(super) fn binds_account(factor: &Factor) -> bool {
    factor.head.as_str() == "partial_triple" || factor.head.as_str() == "total_triple"
}

fn is_of_guard(factor: &Factor) -> bool {
    factor.head.as_str() == "acquiring" || factor.head.as_str() == "releasing"
}

/// A function offers one sort of rule, and a guard's is its only one.
pub(crate) fn check_triples(text: syntax::Term<'_>) -> Result<(), Error>
    panics_only_if { AnttMayPanic }
{
    let product = Product::new(text.as_str());
    let (mut has_plain, mut has_account, mut guards) = (false, false, 0usize);
    for factor in &product.factors {
        has_plain = has_plain || is_plain_triple(factor);
        has_account = has_account || binds_account(factor);
        guards = guards.saturating_add(is_of_guard(factor) as usize);
    }

    if guards
        .saturating_add(has_plain as usize)
        .saturating_add(has_account as usize)
        > 1
    {
        return Err(Error::MixedTriples);
    }
    Ok(())
}

pub(crate) fn only_triple(product: &Product) -> Option<&Factor> {
    match product.factors.as_slice() {
        [only] if is_plain_triple(only) && only.head.as_str() != "total_if" => Some(only),
        _ => None,
    }
}

pub(crate) fn is_one_triple(text: syntax::Term<'_>) -> bool
    panics_only_if { AnttMayPanic }
{
    let product = Product::new(text.as_str());
    only_triple(&product).is_some()
}

pub(crate) fn conjuncts_of(text: syntax::Term<'_>) -> Conjuncts
    panics_only_if { AnttMayPanic }
{
    let product = Product::new(text.as_str());
    for factor in &product.factors {
        if !is_triple(factor) {
            return Conjuncts::WithOthers;
        }
    }

    if product.factors.is_empty() {
        Conjuncts::WithOthers
    } else {
        Conjuncts::OnlyTriples
    }
}

/// Adds what a function's spec says.
pub(crate) fn summarize(
    function: FunctionRef<'_>,
    item: Option<syntax::Item<'_>>,
    mut summary: Summary,
) -> Summary
    panics_only_if { AnttMayPanic }
{
    let Some(text) = spec_of(item) else {
        return summary;
    };

    let product = Product::new(text.as_str());
    let mut triples: usize = 0;
    let (mut is_total, mut has_guard) = (false, false);
    for factor in &product.factors {
        if is_triple(factor) {
            triples = triples.saturating_add(1);
        }
        is_total = is_total
            || ["total", "total_if", "total_triple"].contains(&factor.head.as_str());
        has_guard = has_guard || is_of_guard(factor);
        summary.is_locking = summary.is_locking || has_guard || binds_account(factor);
        summary.acquires = summary.acquires || factor.head.as_str() == "acquiring";
    }

    if has_guard {
        let wording = crate::summary::Wording::of_term("spec", text.as_str());
        summary.wordings.push(wording);
    }

    // Its marks still give its plain contract.
    if has_guard && !summary.acquires && crate::is_drop(function) {
        return summary;
    }

    summary.is_plain = summary.is_plain && !summary.is_locking;
    summary.may_be_total = is_total || has_guard;
    summary.has_requires = triples > 0 && !has_guard && !limits_method(function, text);
    summary.has_ensures = summary.has_requires || summary.acquires;
    summary.has_guarantees = triples > 0;
    summary.has_limit = triples > 0;

    // These clauses are parts of its triples.
    let has_ending = product
        .factors
        .iter()
        .any(|it| it.head.as_str() == "total_if");
    let parts: &[&str] = if summary.acquires {
        &["ensures", "total_if"]
    } else if !summary.has_requires || summary.is_locking || crate::is_main(function.item().get()) {
        &[]
    } else if triples == 1 && has_ending {
        &["requires", "ensures", "total_if"]
    } else {
        &["requires", "ensures"]
    };
    for part in parts {
        summary.written.push(Name::new(part));
    }
    if triples > 1 {
        summary.ghosts.push(Ghost {
            name: Name::new("triple"),
            has_default: false,
        });
    }
    summary
}

/// A spec says everything, so nothing else may, not even its crate's mark.
pub(crate) fn check_is_alone(
    written: &Written<'_>,
    signature: &Signature,
    summary: &Summary,
    has_place: bool,
) -> Result<(), Error> {
    let is_proved = signature.has_body() || written.item.get().is_linked();
    let is_marked = is_proved && summary.never_panics && !summary.is_releasing_drop();

    if all_clauses(written.syntax).len() > 1 || is_marked {
        return Err(Error::SpecNotAlone);
    }
    if !has_place {
        return Err(Error::MisplacedSpec);
    }
    Ok(())
}

/// A condition binds by position, so a parameter's name anywhere else would mislead.
pub(crate) fn check_binders(
    written: &Written<'_>,
    function: FunctionRef<'_>,
    summary: &Summary,
    text: syntax::Term<'_>,
) -> Result<(), Error>
    panics_only_if { AnttMayPanic }
{
    let count = parameter_count(function);
    let first: usize = if summary.binds_account() { 2 } else { 1 };
    for index in 0..count {
        let name = parameter_name(written.syntax, function, index)?;
        if name != "_" && antt::binds_elsewhere(text.as_str(), name, index.saturating_add(first)) {
            return Err(Error::MisplacedBinder);
        }
    }

    if antt::binds_elsewhere(text.as_str(), "result", count.saturating_add(first)) {
        return Err(Error::MisplacedBinder);
    }
    Ok(())
}
