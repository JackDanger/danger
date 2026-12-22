// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure whose `spec` is one `total_triple`. Only a bound with `OnAccount` can call it.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use super::spec::{applied, binders, check_binders};
use super::{Closure, names_in_scope};
use crate::Error;
use crate::names::{Named, logic};
use crate::scope::Value;
use crate::stating::Written;
use crate::terms::Terms;
use antt::{Product, Term};

impl<'a> Closure<'a> {
    pub(crate) fn binds_account(&self) -> bool
        panics_only_if { AnttMayPanic }
    {
        let Some(text) = self.spec() else {
            return false;
        };
        let product = Product::new(text.as_str());
        matches!(product.factors.as_slice(), [only] if only.head.as_str() == "total_triple")
    }
}

/// The part `keyword` of the triple, at this account and at the tuple in the variable `arguments`. `ensures` still
/// takes the result and the new account.
pub(super) fn part_of_triple<'a>(
    written: &Written<'_>,
    terms: &mut Terms<'a>,
    closure: Closure<'_>,
    keyword: &str,
    types: (&Value<'a>, &Value<'a>),
    account: Term,
    arguments: usize,
) -> Result<Term, Error>
    panics_only_if { AnttMayPanic }
{
    let text = closure.spec().ok_or(Error::MisplacedSpec)?;
    check_binders(closure, text, 2)?;
    let product = Product::new(text.as_str());
    let [triple] = product.factors.as_slice() else {
        return Err(Error::MisplacedSpec);
    };

    let (tuple, output) = types;
    let condition = binders(terms, tuple)?.into_pis(Term::UniverseOfBody);
    let limit = binders(terms, tuple)?.into_pis(logic("SmallEffects"));
    let output = terms.value_type(output)?;
    let promise = binders(terms, tuple)?
        .with("_", output)
        .with("_", logic("Account"))
        .into_pis(Term::UniverseOfBody);
    let as_triple = logic("as_one_triple")
        .apply(Term::pi("_", logic("Account"), condition))
        .apply(Term::pi("_", logic("Skipped"), limit))
        .apply(Term::pi("_", logic("Account"), promise));

    let text = Term::let_in(
        &product.variable,
        logic("no_call"),
        written.part_of(text, triple)?,
    );
    let part = Term::project(Term::let_in(&triple.head, as_triple, text), keyword);
    Ok(applied(part.apply(account), tuple, arguments))
}

/// The field `requires` or `ensures` of its `call_once`'s rule, under `depth` variables.
pub(crate) fn condition_of_rule<'a>(
    written: &Written<'a>,
    terms: &mut Terms<'a>,
    keyword: &str,
    types: (&Value<'a>, &Value<'a>),
    depth: usize,
) -> Result<Term, Error>
    panics_only_if { AnttMayPanic }
{
    let closure = written.closure.ok_or(Error::MisplacedSpec)?;
    let (captures, arguments) = (depth.saturating_add(2), depth.saturating_add(3));
    let account = Term::Local(depth);
    let mut claim = part_of_triple(written, terms, closure, keyword, types, account, arguments)?;

    let is_last = keyword == "ensures";
    if is_last {
        claim = claim
            .apply(Term::Local(depth.saturating_add(4)))
            .apply(Term::Local(depth.saturating_add(5)));
    }

    let names: Named = names_in_scope(written, terms, closure, captures, arguments)?;
    let mut condition = names.into_lets(logic("Raised").apply(claim));
    for _ in 0..if is_last { 6usize } else { 4 } {
        condition = Term::lambda("_", condition);
    }
    Ok(condition)
}
