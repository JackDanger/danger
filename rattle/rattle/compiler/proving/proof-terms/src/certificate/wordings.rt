// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The forms of clause that leave no goal. Each is read from antt's parse, and never from the text.

use antt::{Form, Part};
use statements::Summary;

/// What the author wrote for a part of a contract, or for a ghost member.
pub(crate) fn term_of<'s>(summary: &'s Summary, part: &str) -> Option<Part<'s>> {
    for wording in &summary.wordings {
        if wording.part.as_str() == part {
            return Some(wording.term());
        }
    }
    None
}

pub(crate) fn is_true(term: Part<'_>) -> bool {
    term.is_name("⊤") || term.is_name("Unit")
}

/// The member that a clause applies, as in `gives self result` or `elim (text self) [ .. ]`.
pub(crate) fn member_in<'s>(clause: Part<'s>) -> Option<&'s str> {
    Some(matched_by(clause).head()?.0)
}

fn matched_by<'s>(clause: Part<'s>) -> Part<'s> {
    match clause.form() {
        Form::Cases(matched, _) => matched,
        _ => clause,
    }
}

/// Whether such a clause is `⊤` at this value of its member, which is like `λ _ _. ⊤`. Or the value is
/// like `λ _. None`, and the clause has the case `None ↦ ⊤`.
pub(crate) fn is_true_at(clause: Part<'_>, value: Part<'_>) -> bool {
    let (body, binders) = value.body();
    if !matches!(matched_by(clause).head(), Some((_, count)) if count == binders) {
        return false;
    }
    let Form::Cases(_, cases) = clause.form() else {
        return is_true(body);
    };
    for (pattern, claim) in &cases {
        if body.is_name("None") && pattern.is_name("None") && is_true(*claim) {
            return true;
        }
    }
    false
}

/// Whether a guard's limit is `no_effects`, `panics_only_if (Lift ⊥)`, or `specs.only_allocations`.
pub(crate) fn states_no_panic(guard: &Summary) -> bool {
    let Some(limit) = guards_limit(guard) else {
        return false;
    };
    if let Some(cause) = limit.argument_of("panics_only_if")
        && let Some(lifted) = cause.argument_of("Lift")
    {
        return lifted.is_name("⊥");
    }
    limit.is_name("no_effects") || limit.is_name("specs.only_allocations")
}

fn guards_limit<'s>(guard: &'s Summary) -> Option<Part<'s>> {
    let mut factors = vec![term_of(guard, "spec")?.body().0];
    while let Some(factor) = factors.pop() {
        if let Form::Product(first, second) = factor.form() {
            factors.push(first);
            factors.push(second);
        }
        for name in ["acquiring", "releasing"] {
            if let Some(limit) = factor.argument_of(name) {
                return Some(limit.body().0);
            }
        }
    }
    None
}

/// Whether an impl's `pre` is just a bound's, like `F-Fn.pre` or `λ it. F-Fn.pre it`.
pub(crate) fn forwards_pre(implementation: &Summary) -> bool {
    let Some(pre) = term_of(implementation, "pre") else {
        return false;
    };
    let (body, binders) = pre.body();
    let Form::Applied(name, arguments) = body.form() else {
        return false;
    };

    let mut count = 0usize;
    for argument in &arguments {
        if !matches!(argument.form(), Form::Variable(depth) if depth as usize == count) {
            return false;
        }
        count = count.saturating_add(1);
    }
    count == binders && is_bounds_pre(name)
}

/// Whether it is a bound's at a field, like `λ it. F-Fn.pre it.inner`. A parse doesn't show fields.
pub(crate) fn forwards_pre_to_field(implementation: &Summary) -> bool {
    for wording in &implementation.wordings {
        if wording.part.as_str() == "pre"
            && let Some(rest) = wording.text.as_str().trim().strip_prefix("λ ")
            && let Some((binder, body)) = rest.split_once(". ")
            && let Some((name, argument)) = body.split_once(" ")
            && let Some((whole, field)) = argument.split_once(".")
        {
            return is_bounds_pre(name) && whole == binder && !field.contains(" ");
        }
    }
    false
}

fn is_bounds_pre(name: &str) -> bool {
    matches!(name.split_once("-"), Some((_, "Fn.pre" | "FnMut.pre" | "FnOnce.pre")))
}
