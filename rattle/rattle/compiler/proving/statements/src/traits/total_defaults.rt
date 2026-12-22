// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Default bodies that are `#[total]` or `#[never_panics]`, or that have an allowance.
//!
//! Such a body can't assume that it ends itself. So its bound on `Self` has only the trait's required methods
//! and the defaults before it, and it keeps what those keep.

use super::plain_methods;
use crate::functions::allowances::{give_allowance, inherited_text};
use crate::scope::{Shape, Value};
use crate::stating::Located;
use crate::terms::Terms;
use crate::{Allowance, Error, Summaries, Summary, allowance_of, does_nothing};
use base::ItemId;
use limits::Limit;
use types::{FunctionRef, KindRef, LangItem, OwnerRef, PartRef, TraitRef};

/// The methods of its own trait that a function doesn't assume.
pub fn unassumed_methods<'a>(function: FunctionRef<'a>, summary: &Summary) -> Vec<FunctionRef<'a>> {
    let mut left_out = Vec::new();
    if let OwnerRef::Trait(of, _) = &function.owner()
        && (summary.never_panics || allowance_of(summary).restricts())
        && !summary.has_guarantees
        && function.get().has_body()
    {
        for method in of.methods() {
            if method.id() == function.id() || !left_out.is_empty() && method.get().has_body() {
                left_out.push(method);
            }
        }
    }
    left_out
}

/// The same, or for a closure's method those of the function that it is in.
pub fn unassumed_in<'a>(summaries: &Summaries, function: FunctionRef<'a>) -> Vec<FunctionRef<'a>> {
    let outer = match crate::scope::implicit::enclosing_function(function.item()) {
        Ok(Some(it)) => it,
        _ => function,
    };
    match summaries.find(outer.id()) {
        Some(summary) => unassumed_methods(outer, summary),
        None => Vec::new(),
    }
}

/// The same, of the default that an impl's function calls. It is empty for any other function.
pub fn unassumed_by_inherited<'a>(
    summaries: &Summaries,
    function: FunctionRef<'a>,
) -> Vec<FunctionRef<'a>> {
    let items = function.item().items();
    if let Some(id) = items.get().inherited_default(function.id())
        && let (Some(declared), Some(summary)) = (items.find(id), summaries.find(id))
        && let KindRef::Function(default) = &declared.kind()
    {
        return unassumed_methods(*default, summary);
    }
    Vec::new()
}

pub fn is_among(methods: &[FunctionRef<'_>], method: FunctionRef<'_>) -> bool {
    for other in methods {
        if other.id() == method.id() {
            return true;
        }
    }
    false
}

#[derive(Clone, Copy)]
struct Kept {
    ends: bool,
    never_panics: bool,
    allowance: Allowance,
}

/// Gives each function that calls such a default the marks that all the methods it rests on have.
pub(crate) fn mark_inherited(all: &[Located<'_>], summaries: &mut Summaries) {
    let mut inherited = Vec::new();
    for located in all {
        if let KindRef::Function(function) = &located.item.kind()
            && !unassumed_by_inherited(summaries, *function).is_empty()
        {
            inherited.push(*function);
        }
    }

    // One may rest on another, so this repeats until no mark is added.
    loop {
        let mut has_grown = false;
        for function in &inherited {
            let mut below = Vec::new();
            let kept = kept_by(summaries, *function, &mut below);
            if let Some(kept) = summaries.unless_failed(function.id(), kept) {
                has_grown = add_marks(summaries, function.id(), kept, &below) || has_grown;
            }
        }
        if !has_grown {
            return;
        }
    }
}

fn add_marks(summaries: &mut Summaries, id: ItemId, kept: Kept, below: &[ItemId]) -> bool {
    let Some(mut summary) = summaries.find(id).cloned() else {
        return false;
    };
    let is_restricted = kept.allowance.restricts();
    let is_new = kept.ends && !summary.is_marked_total
        || kept.never_panics && !summary.never_panics
        || is_restricted && !allowance_of(&summary).restricts();
    if is_restricted {
        let text = inherited_text(summaries, kept.allowance, below);
        give_allowance(&mut summary, text.as_str());
    }

    summary.is_marked_total = summary.is_marked_total || kept.ends;
    summary.may_be_total = summary.may_be_total || kept.ends;
    summary.never_panics = summary.never_panics || kept.never_panics;
    summaries.insert(id, summary);
    is_new
}

/// `below` gains the default, and each method that it rests on.
fn kept_by(
    summaries: &Summaries,
    function: FunctionRef<'_>,
    below: &mut Vec<ItemId>,
) -> Result<Kept, Error> {
    let nothing = Kept {
        ends: false,
        never_panics: false,
        allowance: Allowance::Unrestricted,
    };
    let OwnerRef::Impl(owner) = &function.owner() else {
        return Ok(nothing);
    };
    let Some(it) = owner.with_trait() else {
        return Ok(nothing);
    };

    let mut terms = Terms::new(owner.item())?;
    let own = terms.scope.own();
    let mut pending = vec![terms.scope.witness_of(it, own)];
    let mut left_out = unassumed_by_inherited(summaries, function);

    let default = function
        .item()
        .items()
        .get()
        .inherited_default(function.id());
    let mut kept = Kept {
        ends: matches!(default, Some(id) if summaries.required(id)?.is_marked_total),
        never_panics: matches!(default, Some(id) if summaries.required(id)?.never_panics),
        allowance: match default {
            Some(id) => allowance_of(summaries.required(id)?),
            None => Allowance::Unrestricted,
        },
    };
    if let Some(id) = default {
        below.push(id);
    }
    let mut left = owner.item().items().get().limits().max_implied_bounds;
    let mut seen: Vec<Value<'_>> = Vec::new();
    while let Some(witness) = pending.pop() {
        if matches!(witness.shape(), Shape::Assumed(_))
            || terms.is_marker(&witness)?
            || seen.iter().any(|it| it.is_same_shape(&witness))
        {
            continue;
        }
        left = left.checked_sub(1).ok_or(Limit::ImpliedBounds)?;
        let Some(implementation) = witness.as_impl() else {
            return Ok(nothing);
        };
        if is_empty_drop(implementation.item().lang()) {
            continue;
        }

        let (of, _) = terms.scope.bound_of(&witness)?;
        let mut methods = plain_methods(of);
        methods.append(&mut crate::counted_methods(summaries, of));
        for method in methods {
            if !is_among(&left_out, method) {
                let id = implementation.id().child(method.item().name());
                kept = both(kept, summaries.required(id)?);
                below.push(id);
            }
        }
        add_witnesses(&mut terms, &witness, of, &mut pending)?;
        // If the first comes up again, all of its methods count.
        if left_out.is_empty() {
            seen.push(witness);
        }
        left_out = Vec::new();
    }
    Ok(kept)
}

/// These two impls have a spec in place of a mark.
fn is_empty_drop(lang: Option<LangItem>) -> bool {
    matches!(lang, Some(LangItem::DropForCopy | LangItem::DropForMut))
}

fn both(kept: Kept, method: &Summary) -> Kept {
    let by_marks = !method.has_guarantees;
    Kept {
        ends: kept.ends
            && (method.keeps_defaults
                || by_marks && method.is_marked_total
                || method.says_only_when_it_panics()),
        never_panics: kept.never_panics
            && (method.keeps_defaults
                || by_marks && method.never_panics
                || method.says_only_when_it_ends()),
        allowance: if does_nothing(method) {
            kept.allowance
        } else {
            kept.allowance.or(allowance_of(method))
        },
    }
}

/// Those of an impl's own bounds, and of its trait's.
fn add_witnesses<'a>(
    terms: &mut Terms<'a>,
    witness: &Value<'a>,
    of: TraitRef<'a>,
    pending: &mut Vec<Value<'a>>,
) -> Result<(), Error> {
    for argument in &witness.arguments().values {
        if terms.scope.stated_trait(argument)?.is_some() {
            pending.push(argument.clone());
        }
    }

    let mut index = 0u32;
    for part in &of.parts() {
        if let PartRef::Witness(_) = part {
            pending.push(terms.scope.part(witness, index)?);
        }
        index = index.saturating_add(1);
    }
    Ok(())
}
