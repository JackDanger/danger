// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A derived drop, clone or `Debug` is `#[total]` in any crate, if each function that it may call is.

use crate::stating::Located;
use crate::uses::Mentions;
use crate::{Summaries, Summary};
use base::ItemId;
use std::collections::{BTreeMap, BTreeSet};
use types::{
    FunctionRef, Head, HeadRef, ImplRef, Implementation, KindRef, LangItem, Origin, OwnerRef,
};

/// One may rest on another, so this repeats until no mark is added. A recursive type's never gets one.
pub(crate) fn mark_derived_drops(
    all: &[Located<'_>],
    mentions: &Mentions,
    summaries: &mut Summaries,
) {
    let (mut unmarked, debugs) = (Vec::new(), crate::derived_debug_methods(all));
    for located in all {
        if let KindRef::Function(function) = &located.item.kind()
            && is_plain_derive(*function, &debugs)
            && !crate::clauses::has_attribute(Some(located.syntax), "partial")
            && matches!(summaries.find(function.id()), Some(it) if !it.is_marked_total)
        {
            unmarked.push(*function);
        }
    }

    loop {
        let mut left = Vec::new();
        for &function in &unmarked {
            let passes_impls = debugs.contains_key(&function.id());
            if calls_only_total(function, passes_impls, mentions, summaries)
                && let Some(mut summary) = summaries.find(function.id()).cloned()
            {
                summary.is_marked_total = true;
                summary.may_be_total = true;
                summary.never_panics = true;
                summaries.insert(function.id(), summary);
            } else {
                left.push(function);
            }
        }
        if left.len() == unmarked.len() {
            return;
        }
        unmarked = left;
    }
}

/// A `dyn`'s drop may run forever, whatever the mark on its pointer's. An opaque type hides what its drop does.
fn is_plain_derive(function: FunctionRef<'_>, debugs: &BTreeMap<ItemId, bool>) -> bool {
    if let OwnerRef::Impl(owner) = &function.owner()
        && (debugs.contains_key(&function.id()) || is_drop_or_clone(function, *owner))
        && let HeadRef::Named(data) = &owner.self_ty().head_ref()
    {
        for ty in data.item().types() {
            if ty.head() == Head::Dyn {
                return false;
            }
        }
        return true;
    }
    false
}

fn is_drop_or_clone(function: FunctionRef<'_>, owner: ImplRef<'_>) -> bool {
    matches!(function.get().implementation(), Implementation::Derived)
        && crate::opaque_type_of(function.item()).is_none()
        && (crate::is_drop(function)
            || owner.get().origin() == Origin::Derived && function.item().name() == "clone")
}

/// If it `passes_impls` to other functions, their supertraits and associated types' bounds count too.
fn calls_only_total(
    function: FunctionRef<'_>,
    passes_impls: bool,
    mentions: &Mentions,
    summaries: &Summaries,
) -> bool {
    let Some(named) = mentions.get(&function.id()) else {
        return false;
    };

    let (items, mut seen, mut pending) = (
        function.item().items(),
        BTreeSet::<ItemId>::new(),
        named.clone(),
    );
    while let Some(id) = pending.pop() {
        // A tuple has no item, and nor may an impl that another crate keeps private.
        let Some(item) = items.find(id) else {
            if mentions.contains_key(&id) {
                return false;
            }
            continue;
        };
        match &item.kind() {
            KindRef::Function(_)
                if !matches!(summaries.find(id), Some(it) if is_total_by_marks(it)) => {
                return false;
            }
            // These two have a spec in place of a mark.
            KindRef::Impl(_)
                if matches!(
                    item.lang(),
                    Some(LangItem::DropForCopy | LangItem::DropForMut)
                ) => {}
            KindRef::Impl(it) if !seen.contains(&id) => {
                seen.insert(id);
                for method in it.methods() {
                    pending.push(method.id());
                }
                if passes_impls
                    && let Some(parts) = mentions.get(&id)
                {
                    pending.extend_from_slice(parts);
                }
            }
            _ => {}
        }
    }
    true
}

fn is_total_by_marks(function: &Summary) -> bool {
    function.keeps_defaults || function.is_marked_total && !function.has_guarantees
}
