// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What other crates' proofs need to know of a crate's types, and can't see in its interface.

use crate::Error;
use crate::headers::{Headers, closed_items};
use base::{IdVec, ItemId, Name};
use codegen::Named;
use statements::{Asks, MarkerRule, Summaries};
use types::{ItemKind, KindRef};

/// Nothing may depend on the fields of a `hidden` type.
#[never_panics]
pub fn private_fields(
    headers: &Headers,
    hidden: &[ItemId],
) -> Result<Vec<Named<IdVec<(), Name>>>, Vec<Error>> {
    let items = closed_items(&headers.definitions, &headers.earlier)?;
    let mut all = Vec::new();
    for id in headers.locations.keys() {
        if let Some(item) = items.find(*id)
            && let KindRef::Type(ty) = &item.kind()
            && !hidden.contains(id)
            && let Some(names) = statements::private_field_names(*ty)
        {
            all.push(Named::new(*id, Name::new(item.name()), IdVec::from_vec(names)));
        }
    }
    Ok(all)
}

#[never_panics]
pub fn unvarying(headers: &Headers) -> Vec<Named<IdVec<(), bool>>> {
    let mut all = Vec::new();
    for id in headers.locations.keys() {
        if let Some(item) = headers.definitions.items().find(*id)
            && let ItemKind::Type(definition) = item.kind()
        {
            let mut each = Vec::new();
            for position in 0..definition.variances().len() {
                each.push(headers.summaries.is_unvarying(*id, position));
            }
            if each.contains(&true) {
                all.push(Named::new(*id, Name::new(item.name()), IdVec::from_vec(each)));
            }
        }
    }
    all
}

#[never_panics]
pub fn load_unvarying(all: &[Named<IdVec<(), bool>>], summaries: &mut Summaries) {
    for it in all {
        for (position, is_unvarying) in it.item().as_slice().iter().enumerate() {
            if *is_unvarying {
                summaries.insert_unvarying(it.id(), position);
            }
        }
    }
}

/// In a written rule, each impl starts with one of these. Every other number is one thing that it asks: twice
/// a parameter's index, plus one for `Sync`.
const SEND_IMPL: u64 = 0x1_0000_0000;

const SYNC_IMPL: u64 = 0x1_0000_0001;

#[never_panics]
pub fn rules(headers: &Headers) -> Vec<Named<IdVec<(), u64>>> {
    let mut all = Vec::new();
    for id in headers.locations.keys() {
        if let Some(rule) = headers.summaries.marker_rule(*id)
            && let Some(item) = headers.definitions.items().find(*id)
            && !headers.unstated.contains(id)
        {
            let mut written = Vec::new();
            write_impl(SEND_IMPL, rule.asks(false), &mut written);
            write_impl(SYNC_IMPL, rule.asks(true), &mut written);
            all.push(Named::new(*id, Name::new(item.name()), IdVec::from_vec(written)));
        }
    }
    all
}

#[never_panics]
fn write_impl(start: u64, asks: Option<&[(usize, bool)]>, written: &mut Vec<u64>) {
    if let Some(asks) = asks {
        written.push(start);
        for &(index, is_sync) in asks {
            written.push((index as u64).saturating_mul(2) | u64::from(is_sync));
        }
    }
}

#[never_panics]
pub fn load_rules(all: &[Named<IdVec<(), u64>>], summaries: &mut Summaries) {
    for it in all {
        let rule = MarkerRule {
            for_send: read_impl(SEND_IMPL, it.item().as_slice()),
            for_sync: read_impl(SYNC_IMPL, it.item().as_slice()),
        };
        summaries.insert_marker_rule(it.id(), rule);
    }
}

#[never_panics]
fn read_impl(start: u64, written: &[u64]) -> Option<Asks> {
    let (mut asks, mut is_within) = (Vec::new(), false);
    for &number in written {
        if number >= SEND_IMPL {
            is_within = number == start;
        } else if is_within {
            asks.push(((number / 2) as usize, number % 2 == 1));
        }
    }

    if written.contains(&start) {
        Some(asks)
    } else {
        None
    }
}
