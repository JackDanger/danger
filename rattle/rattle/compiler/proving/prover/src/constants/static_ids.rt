// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A spec can name a static's id as `types.NAME-id`, even if the static is private.
//!
//! It is stated only if `specs/` spells that name, and nothing else in `types` has it.

use crate::headers::Headers;
use antt::{Module, Signature};
use base::{ItemId, Name};
use quote::quote_id;
use statements::{logic, part_name};
use std::collections::BTreeSet;
use types::ItemKind;

#[never_panics]
pub(super) fn among(words: &BTreeSet<String>, headers: &Headers) -> Vec<Name> {
    let mut named = Vec::new();
    for id in headers.locations.keys() {
        if let Some(name) = name_for(*id, headers)
            && words.contains(&name)
        {
            named.push(Name::from_string(name));
        }
    }
    named
}

#[never_panics]
pub(super) fn define(
    named: &BTreeSet<String>,
    taken: &BTreeSet<String>,
    headers: &Headers,
    types: &mut Module,
) {
    types.set_signature(Signature::empty());
    for (id, location) in &headers.locations {
        if let Some(name) = name_for(*id, headers)
            && named.contains(&name)
            && !taken.contains(&name)
        {
            types.define(&name, logic("ℕ"), quote_id(*id), Some(*location));
        }
    }
    types.set_signature(Signature::plain());
}

#[never_panics]
fn name_for(id: ItemId, headers: &Headers) -> Option<String> {
    let item = headers.definitions.items().find(id)?;
    match item.kind() {
        ItemKind::Static(_) => Some(part_name(item.path(), "id")),
        _ => None,
    }
}
