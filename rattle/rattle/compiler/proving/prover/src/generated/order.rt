// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Explains why a destructor may find a thread local destroyed.

use antt::Location;
use base::ItemId;
use goals::{Plan, Planned};
use types::{FullName, ItemKind};

/// A message for each one that the accessor's destructor needs, and that its thread local doesn't use.
#[never_panics]
pub fn missing_uses(
    plan: &Plan<'_>,
    accessor: &Planned,
    location: Location,
) -> Vec<(Location, String)> {
    let (own, mut missing) = (plan.summaries().used_by(accessor.id()), Vec::new());
    let [user] = own else {
        return missing;
    };

    let mut known = statements::used_below(plan.summaries(), own);
    known.push(user.clone());
    for it in accessor.uses() {
        for local in needed_by(plan, it.id()) {
            if !known.contains(local) {
                known.push(local.clone());
                missing.push((location, explain(plan, user, it.id(), local)));
            }
        }
    }
    missing
}

/// It follows the calls as far as this crate has them.
#[never_panics]
fn explain<'a>(
    plan: &Plan<'a>,
    user: &'a FullName,
    mut function: ItemId,
    local: &'a FullName,
) -> String {
    let (user, used) = (name_in_uses(plan, user), name_in_uses(plan, local));
    let mut text = format!("dropping `{user}` needs `{used}`, which may be dropped first");
    let mut seen = Vec::new();
    while let Some(item) = plan.items().find(function) {
        text.push_str(&format!("\nthrough `{}`", item.path().as_str()));
        seen.push(function);

        let Some(next) = callee_that_needs(plan, function, local, &seen) else {
            break;
        };
        function = next;
    }
    text.push_str(&format!("\nadd `{used}` to the `uses` of `{user}`"));
    text
}

/// What either `thread_local!` declared, if this crate can name that, or else the nearest public type that
/// uses it, like `Global`.
#[never_panics]
fn name_in_uses<'a>(plan: &Plan<'a>, local: &'a FullName) -> &'a str {
    let slot = local
        .as_str()
        .strip_suffix("::SLOT")
        .unwrap_or(local.as_str());
    let declared = slot.strip_suffix("::__SLOT").unwrap_or(slot);
    let (mut name, mut lowest) = (declared, u64::MAX);
    for item in plan.items().all() {
        let path = item.path();
        match item.kind() {
            ItemKind::Const(_)
                if path.as_str() == declared
                    && (item.is_public() || path.first() == plan.krate()) => {
                return declared;
            }
            ItemKind::Type(_)
                if item.is_public()
                    && item.stage() < lowest
                    && !path.as_str().ends_with("::LocalKey")
                    && statements::used_below(plan.summaries(), &[path.clone()]).contains(local) =>
                {
                    name = path.as_str();
                    lowest = item.stage();
                }
            _ => {}
        }
    }
    name
}

#[never_panics]
fn needed_by<'a>(plan: &Plan<'a>, id: ItemId) -> &'a [FullName] {
    match plan.callee(id) {
        Some(_) => plan.summaries().asked_by(id),
        None => &[],
    }
}

#[never_panics]
fn callee_that_needs(
    plan: &Plan<'_>,
    function: ItemId,
    local: &FullName,
    seen: &[ItemId],
) -> Option<ItemId> {
    for it in plan.function(function)?.uses() {
        if !seen.contains(&it.id()) && needed_by(plan, it.id()).contains(local) {
            return Some(it.id());
        }
    }
    None
}
