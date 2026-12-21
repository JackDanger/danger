// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refuses clauses and marks that can't go together.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use super::Role;
use crate::callable::has_traits_spec;
use crate::clauses::{all_clauses, has_attribute, is_marked, limit_of, plain_clauses};
use crate::stating::Written;
use crate::{Error, Summary};
use types::FunctionRef;

pub(super) fn check_guarantees(
    written: &Written<'_>,
    function: FunctionRef<'_>,
    summary: &Summary,
    role: &Role<'_>,
) -> Result<(), Error> {
    let has_body = function.get().has_body();
    let marks = if has_attribute(written.syntax, "total") {
        1
    } else {
        0
    };
    let totals = plain_clauses(written.syntax, "total_if")
        .len()
        .saturating_add(marks);
    let panic_marks = if has_attribute(written.syntax, "never_panics") {
        1
    } else {
        marks
    };
    let panic_clauses = plain_clauses(written.syntax, "panics_only_if").len();

    // A trait has one member for both, so only a function outside one may have that clause and a limit.
    let is_apart = panic_clauses > 0 && matches!(role, Role::Function);
    let panics = panic_clauses
        .saturating_add(panic_marks)
        .saturating_add((limit_of(written.syntax).is_some() && !is_apart) as usize);

    let is_marked_default = !crate::unassumed_methods(function, summary).is_empty();
    let allowed = if is_marked_default {
        (marks, panic_marks)
    } else {
        (0, 0)
    };
    if matches!(role, Role::TraitMethod(..))
        && (totals > allowed.0 || panics > allowed.1 || !has_body && is_marked(written.syntax))
    {
        return Err(Error::GuaranteeOnTrait);
    }
    if matches!(role, Role::TraitMethod(..))
        && has_body
        && !is_marked_default
        && (summary.never_panics || summary.may_be_total)
    {
        return Err(Error::TotalDefaultMethod);
    }
    if matches!(role, Role::ImplMethod(..))
        && has_traits_spec(written.summaries, function)?
        && (!all_clauses(written.syntax).is_empty()
            || summary.is_unconfined
            || summary.never_panics)
    {
        return Err(Error::SpecNotAlone);
    }
    if totals > 1 || panics > 1 {
        return Err(Error::GuaranteeTwice);
    }
    Ok(())
}

/// Whether the text is `λ run. limited_to (..) this-clauses run` and no more. Anything around that could change the limit.
pub(super) fn is_just_a_limit(text: &str) -> bool
    panics_only_if { AnttMayPanic }
{
    let packed = |text: &str| text.replace(" ", "").as_str().replace("\n", "");
    let found = antt::arguments(text, "limited_to", 0);
    let [limit] = found.as_slice() else {
        return false;
    };

    let (whole, limit) = (packed(text), packed(limit.as_str()));
    whole == format!("λrun.limited_to{limit}this-clausesrun")
        || whole == format!("λrun.limited_to({limit})this-clausesrun")
}

pub(super) fn check_kinds(
    written: &Written<'_>,
    summary: &Summary,
    role: &Role<'_>,
) -> Result<(), Error> {
    let kinds = (summary.has_starred as usize).saturating_add(summary.has_io as usize);

    if written.syntax.is_some_and(|it| it.is_async())
        && (kinds > 0 || summary.has_rows || summary.keeps_defaults || !summary.ghosts.is_empty())
    {
        return Err(Error::ClauseOnAsyncFunction);
    }

    if limit_of(written.syntax).is_some() && summary.has_rows {
        return Err(Error::MisplacedSpec);
    }

    if is_async_under_clause(written, role)? {
        return Err(Error::ClauseOnAsyncMethod);
    }

    let is_method = !matches!(role, Role::Function);
    if kinds > 1 || is_method && (kinds > 0 && !summary.has_starred || summary.has_rows) {
        return Err(Error::ClausesConflict);
    }
    Ok(())
}

/// A trait's clause is about the future, but an `async fn`'s is about its output.
fn is_async_under_clause(written: &Written<'_>, role: &Role<'_>) -> Result<bool, Error> {
    Ok(match (role, &written.item.kind()) {
        (Role::TraitMethod(..), _) => {
            written.syntax.is_some_and(|it| it.is_async())
                && !all_clauses(written.syntax).is_empty()
        }
        (Role::ImplMethod(method, _), types::KindRef::Function(own)) if own.get().is_async() => {
            let declared = written.summaries.required(method.id())?;
            declared.has_requires || declared.has_ensures
        }
        _ => false,
    })
}
