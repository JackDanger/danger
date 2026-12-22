// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which thread locals a function needs alive: those that it passes to `replace` or `lend`, and those that
//! the items which it names need, or else those that its `total_if` names. This isn't trusted, since a list
//! that is too short has no proof.

use crate::data::stages::{has_destructor, is_staged};
use crate::names::part_name;
use crate::opaque::opaque_type_of;
use crate::{Located, Summaries, Summary};
use base::ItemId;
use std::collections::BTreeMap;
use types::{ClosedItems, FullName, KindRef};

/// The items that each function or impl names in MIR. An impl names its methods.
pub type Mentions = BTreeMap<ItemId, Vec<ItemId>>;

/// It gives a list for each function that needs any, of those that are linked or in `mentions`. An impl passes on
/// what it names, and so does a function with no summary yet.
pub(crate) fn infer(
    items: ClosedItems<'_>,
    all: &[Located<'_>],
    mentions: &Mentions,
    summaries: &Summaries,
) -> BTreeMap<ItemId, Vec<FullName>> {
    let replace = ItemId::root("os").child("thread_local").child("replace");
    let lend = ItemId::root("os").child("thread_local").child("lend");
    let (mut namers, mut pending) = (BTreeMap::new(), needed_by_linked(all, summaries));
    for (id, named) in mentions {
        if let Some(summary) = summaries.find(*id)
            && summary.states_alive()
            && let Some(function) = items.find(*id)
        {
            let stated = stated_by(items, function.path().first(), summary);
            let is_spelled_out = !stated.is_empty() || summary.ends_if("AreAlive []");
            for local in stated {
                pending.push((*id, local));
            }
            if is_spelled_out {
                continue;
            }
        }

        let is_accessor = named.contains(&replace) || named.contains(&lend);
        if is_accessor {
            for local in named.iter().filter_map(|it| items.find(*it)) {
                if has_destructor(local) {
                    pending.push((*id, local.path().clone()));
                }
            }
        }

        let passes_on = is_impl(items, *id)
            || summaries.find(*id).is_none_or(|it| it.has_total_calls());
        if passes_on && !runs_no_code(items, *id) {
            for other in named {
                // An accessor names the value's `Drop` for the destructor, and doesn't call it.
                if is_accessor && is_impl(items, *other) {
                    continue;
                }
                namers.entry(*other).or_insert(Vec::new()).push(*id);
                if !mentions.contains_key(other) {
                    for local in summaries.needed_by(items, *other) {
                        pending.push((*id, local.clone()));
                    }
                }
            }
        }
    }

    let mut needed = BTreeMap::new();
    while let Some((id, local)) = pending.pop() {
        let known: &mut Vec<FullName> = needed.entry(id).or_insert(Vec::new());
        if known.contains(&local) {
            continue;
        }
        known.push(local.clone());
        if let Some(all) = namers.get(&id) {
            for namer in all {
                pending.push((*namer, local.clone()));
            }
        }
    }

    let mut highest = BTreeMap::new();
    for (id, locals) in &needed {
        if !is_impl(items, *id) {
            highest.insert(*id, highest_of(summaries, locals));
        }
    }
    highest
}

/// A linked function needs the linked types of its module and what its `total_if` names, whatever its body
/// comes to be.
fn needed_by_linked(all: &[Located<'_>], summaries: &Summaries) -> Vec<(ItemId, FullName)> {
    let (mut linked, mut needed) = (Vec::new(), Vec::new());
    for it in all {
        if it.item.get().is_linked() {
            linked.push(it.item);
        }
    }
    for function in &linked {
        for ty in &linked {
            if let (KindRef::Function(_), KindRef::Type(_)) = (function.kind(), ty.kind())
                && module_of(function.path()) == module_of(ty.path())
            {
                needed.push((function.id(), ty.path().clone()));
            }
        }
        if let Some(summary) = summaries.find(function.id())
            && summary.states_alive()
        {
            for local in stated_by(function.items(), function.path().first(), summary) {
                needed.push((function.id(), local));
            }
        }
    }
    needed
}

fn module_of(path: &FullName) -> Option<&str> {
    path.as_str().strip_suffix(path.last())
}

/// Those whose stage it names, as `types.NAME-stage` or `specs.NAME-stage`.
fn stated_by(items: ClosedItems<'_>, krate: &str, summary: &Summary) -> Vec<FullName> {
    let mut stated = Vec::new();
    for item in items.get().all() {
        if item.stage() > 0 && items.find(item.id()).is_some_and(|it| is_staged(it)) {
            let stage = part_name(item.path(), "stage");
            if item.path().first() == krate && summary.ends_if(&format!("types.{stage}"))
                || summary.ends_if(&format!("specs.{stage}"))
            {
                stated.push(item.path().clone());
            }
        }
    }
    stated
}

fn is_impl(items: ClosedItems<'_>, id: ItemId) -> bool {
    matches!(items.find(id), Some(item) if matches!(item.kind(), KindRef::Impl(_)))
}

/// Whether it only makes a future or takes its result. Its MIR still names what the `async fn`'s body does.
pub fn runs_no_code(items: ClosedItems<'_>, id: ItemId) -> bool {
    if let Some(item) = items.find(id)
        && let KindRef::Function(function) = item.kind()
    {
        let is_of_future = opaque_type_of(item).is_some();
        return function.get().is_async() || is_of_future && item.name() == "finish";
    }
    false
}

/// Those that these declare that they use, directly or not.
pub fn used_below(summaries: &Summaries, locals: &[FullName]) -> Vec<FullName> {
    let (mut lower, mut next) = (Vec::new(), 0usize);
    for local in locals {
        add_new(summaries.used_by(local.id()), &mut lower);
    }
    while let Some(id) = lower.get(next).map(|it| it.id()) {
        add_new(summaries.used_by(id), &mut lower);
        next = next.saturating_add(1);
    }
    lower
}

/// Leaves out those that another one uses, and sorts the rest.
fn highest_of(summaries: &Summaries, locals: &[FullName]) -> Vec<FullName> {
    let (lower, mut highest) = (used_below(summaries, locals), BTreeMap::new());
    for local in locals {
        if !lower.contains(local) {
            highest.insert(local.id(), local.clone());
        }
    }

    let mut sorted = Vec::new();
    for local in highest.values() {
        sorted.push(local.clone());
    }
    sorted
}

fn add_new(locals: &[FullName], all: &mut Vec<FullName>) {
    for local in locals {
        if !all.contains(local) {
            all.push(local.clone());
        }
    }
}
