// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bounds whose methods a `drop` doesn't assume.
//!
//! A value may outlive the lifetimes in a type argument that its drop ignores or only drops. Its caller then
//! can't show that any other method of that type is safe to call, nor one of a bound that mentions it.
//!
//! A trait's supplied method assumes none, so an impl's confined member can call its default.

use crate::Error;
use crate::names::is_of_closure;
use crate::scope::{Slot, Sort, Value};
use crate::terms::Terms;
use types::{DropUse, ItemRef, LangItem};

/// Each one's witness, after its slot.
pub fn idle_bounds<'a>(terms: &mut Terms<'a>) -> Result<Vec<(Slot, Value<'a>)>, Error> {
    let mut idle = Vec::new();
    let is_supplied = terms.item.items().get().is_supplied(terms.item.id());
    if !is_supplied && !matches!(terms.item.name(), "drop" | "drops_nothing") {
        return Ok(idle);
    }

    let own = terms.scope.own();
    for slot in &terms.scope.slots_of(Sort::Witness) {
        if is_supplied {
            idle.push((slot.clone(), terms.scope.follow(&slot.path, &own)?));
            continue;
        }

        // A family's table has such a slot too.
        if slot.name.as_str().ends_with("-witness")
            && let Some(bound) = dangling_bound(terms.item, &slot.path)
        {
            let witness = terms.scope.follow(&slot.path, &own)?;
            if !is_safe_to_call(terms, &witness, bound)? {
                idle.push((slot.clone(), witness));
            }
        }
    }
    Ok(idle)
}

pub(crate) fn is_idle<'a>(terms: &mut Terms<'a>, witness: &Value<'a>) -> Result<bool, Error> {
    for (_, other) in &idle_bounds(terms)? {
        if other.is(witness) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether it is the hidden lifetime of one of them, which only their methods need to last.
pub(crate) fn is_lifetime_of(slot: &Slot, idle: &[(Slot, Value<'_>)]) -> bool {
    for (witness, _) in idle {
        if slot.sort == Sort::HiddenLifetime && slot.path == witness.path {
            return true;
        }
    }
    false
}

/// The bound that a path starts at, if it mentions what may dangle. A closure has none, since its type
/// doesn't say which of its function's parameters its captures use.
fn dangling_bound(item: ItemRef<'_>, path: &[u32]) -> Option<u32> {
    let bound = *path.first()?;
    if !item.dangling_parameters().contains(&bound) || is_of_closure(item.path()) {
        return None;
    }
    Some(bound)
}

/// Whether that bound holds only for the call.
pub(crate) fn may_dangle(item: ItemRef<'_>, path: &[u32]) -> bool {
    matches!(dangling_bound(item, path), Some(bound) if item.bound_may_dangle(bound))
}

/// Whether the `drop` still assumes the methods of a witness that is within such a bound.
fn is_safe_to_call<'a>(
    terms: &mut Terms<'a>,
    witness: &Value<'a>,
    bound: u32,
) -> Result<bool, Error> {
    let (of, at) = terms.scope.bound_of(witness)?;
    let is_drop = of.item().lang() == Some(LangItem::Drop);

    Ok(match terms.item.dangling_subject(bound) {
        Some((subject, DropUse::Drops)) => is_drop
            && at.value(0)?.is(&terms.scope.own().value(subject as usize)?),
        Some(_) => false,
        // A derived one drops only its fields, and whatever that uses is live.
        None => {
            is_drop && !terms.item.is_of_written_drop() && !terms.item.is_beside_fields(bound)
                || !terms.scope.mentions_dead(witness)
        }
    })
}
