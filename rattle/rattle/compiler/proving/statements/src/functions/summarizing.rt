// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What other items may know of a function's contract.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use crate::clauses::{
    self, all_clauses, field_names, has_attribute, named_clause, plain_clauses, starred_clauses,
};
use crate::functions::{beside, contents, futures, is_exported, specs};
use crate::opaque::opaque_type_of;
use crate::scope::{Scope, Sort};
use crate::summary::POINTER_FLAG;
use crate::{Ghost, Summary};
use base::Name;
use types::{FunctionRef, Head};

pub(crate) fn summarize(
    function: FunctionRef<'_>,
    written: Option<syntax::Item<'_>>,
    outer: crate::summary::Marks,
) -> Summary
    panics_only_if { AnttMayPanic }
{
    let mut summary = contents::summarize(function, summarize_clauses(function, written, outer));
    summary.wordings = clauses::wordings(&all_clauses(written));
    if let Some(text) = clauses::limit_of(written) {
        let wording = crate::summary::Wording::of_term("limit", text.as_str());
        summary.wordings.push(wording);
    }
    summary = beside::summarize(written, summary);

    // No mark cancels `#![never_panics]`, so a spec that does says more than `main`'s may.
    if outer.never_panics && !summary.never_panics && crate::is_main(function.item().get()) {
        summary.has_guarantees = true;
    }
    futures::share_of(function, specs::summarize(function, written, summary))
}

/// For a function that has no syntax of its own.
pub(crate) fn summarize_unwritten(
    function: FunctionRef<'_>,
    outer: crate::summary::Marks,
) -> Summary {
    futures::share_of(function, summarize_clauses(function, None, outer))
}

/// All but the wordings, and what a spec says.
fn summarize_clauses(
    function: FunctionRef<'_>,
    written: Option<syntax::Item<'_>>,
    outer: crate::summary::Marks,
) -> Summary {
    let outer = outer.inherited_by(function.item().get());
    let mut ghosts = Vec::new();
    for clause in plain_clauses(written, "ghost") {
        ghosts.push(Ghost {
            name: Name::new(clause.name().map_or("", |name| name.as_str())),
            has_default: false,
        });
    }

    let has = |keyword: &str| !plain_clauses(written, keyword).is_empty();
    let has_named = |keyword: &str, name: &str| named_clause(written, keyword, name).is_some();

    let is_supplied = crate::callable::is_supplied(function);
    let is_marked_total = is_supplied
        || has_attribute(written, "total")
        || outer.is_total && !has_attribute(written, "partial");
    let has_starred = has_starred_clause(written);
    let has_limit = clauses::limit_of(written).is_some();

    let has_io = has_named("requires", "io")
        || has_named("always", "io")
        || has_named("ensures", "io");
    let has_only_rows = has_named("spec", "rows")
        && written.is_some_and(|it| it.is_unsafe())
        && !(has("requires")
            || has("ensures")
            || has("total_if")
            || has("panics_only_if")
            || has_attribute(written, "total")
            || has_attribute(written, "never_panics")
            || has_starred);

    Summary {
        is_exported: is_exported(function),
        may_be_total: has("total_if") || is_marked_total,
        is_marked_total,
        never_panics: is_marked_total
            || outer.never_panics
            || has_attribute(written, "never_panics"),
        has_requires: has("requires"),
        has_ensures: has("ensures"),
        has_promise: has("ensures") && opaque_type_of(function.item()).is_some(),
        has_canceled: has("canceled"),
        has_guarantees: has("total_if") || has("panics_only_if") || has_limit,
        keeps_defaults: has_named("spec", "defaults")
            || has_limit && is_marked_total && !has("total_if") && !has("panics_only_if"),
        has_starred,
        has_starred_requires: !starred_clauses(written, "requires").is_empty(),
        has_rows: has_named("spec", "rows"),
        is_locking: false,
        has_io,
        is_plain: !has_only_rows && (!has_io || has_attribute(written, "unconfined")),
        is_unconfined: has_attribute(written, "unconfined")
            || outer.is_unconfined && !has_io && !is_supplied,
        has_limit,
        acquires: false,
        requires_fields: field_names(written, "requires"),
        ensures_fields: field_names(written, "ensures"),
        ghosts,
        parameters: crate::clauses::parameter_names(written),
        wordings: Vec::new(),
        uses: Vec::new(),
        written: words_of(function, written),
    }
}

fn words_of(function: FunctionRef<'_>, written: Option<syntax::Item<'_>>) -> Vec<Name> {
    let mut words = clauses::written_keywords(&all_clauses(written));
    for keyword in ["total_if", "panics_only_if"] {
        let word = crate::summary::bounds_word(keyword);
        for clause in plain_clauses(written, keyword) {
            if syntax::antt_mentions(clause.text().as_str().as_bytes(), word.as_bytes()) {
                words.push(Name::new(word));
            }
        }
    }
    if names_a_flag(function, written) {
        words.push(Name::new(POINTER_FLAG));
    }
    words
}

fn names_a_flag(function: FunctionRef<'_>, written: Option<syntax::Item<'_>>) -> bool {
    for clause in all_clauses(written) {
        // Few clauses pass this test, so few functions need their scope here.
        let text = clause.text().as_str();
        if !text.contains(POINTER_FLAG) {
            continue;
        }
        for flag in &flags_of(function, written) {
            if syntax::antt_mentions(text.as_bytes(), flag.as_bytes()) {
                return true;
            }
        }
    }
    false
}

/// A flag has its slot's name, and perhaps one after a parameter.
fn flags_of(function: FunctionRef<'_>, written: Option<syntax::Item<'_>>) -> Vec<String> {
    let mut flags = Vec::new();
    if let Ok(scope) = &Scope::new(function.item()) {
        for slot in &scope.slots_of(Sort::PointerIsTotal) {
            flags.push(String::from(slot.name.as_str()));
        }
    }

    let names = clauses::parameter_names(written);
    for (name, ty) in names.iter().zip(function.ty().children().skip(1)) {
        if matches!(ty.head(), Head::Function { .. }) {
            flags.push(format!("{}-fn-{POINTER_FLAG}", name.as_str()));
        }
    }
    flags
}

pub(super) fn has_starred_clause(written: Option<syntax::Item<'_>>) -> bool {
    !starred_clauses(written, "requires").is_empty()
        || !starred_clauses(written, "ensures").is_empty()
}
