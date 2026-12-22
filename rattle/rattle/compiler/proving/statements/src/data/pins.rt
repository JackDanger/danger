// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a type's pinned state may come from, since other crates don't see a private `pin` field.
//!
//! Only generated proofs ask. No statement depends on this.

use crate::Summaries;
use crate::data::markers::is_its_fields;
use crate::stating::Located;
use types::{DataRef, Head, KindRef};

#[derive(Clone, Copy)]
pub enum PinSource {
    /// An `impl Owns`, which is its own or that of a type which it pins.
    Owns,
    Parameter(usize),
}

/// Notes those of a crate's types.
pub(crate) fn find_pin_sources(all: &[Located<'_>], summaries: &mut Summaries) {
    let mut has_grown = true;
    while has_grown {
        has_grown = false;
        for located in all {
            if let KindRef::Type(ty) = &located.item.kind() {
                for source in sources_of(*ty, summaries) {
                    has_grown |= summaries.insert_pin_source(ty.id(), source);
                }
            }
        }
    }
}

fn sources_of(whole: DataRef<'_>, summaries: &Summaries) -> Vec<PinSource> {
    if whole.get().pin_fields().is_empty() {
        return Vec::new();
    }
    if !is_its_fields(whole) {
        return vec![PinSource::Owns];
    }

    let (mut pending, mut found) = (Vec::new(), Vec::new());
    for (_, fields) in whole.variants_with_fields() {
        for &(field, ty) in fields.iter() {
            if field.is_pinned() {
                pending.push(ty);
            }
        }
    }

    while let Some(ty) = pending.pop() {
        match ty.head() {
            Head::Parameter(index) => found.push(PinSource::Parameter(index as usize)),
            Head::Named(id) if summaries.has_pin_source(id, PinSource::Owns) => {
                found.push(PinSource::Owns)
            }
            Head::Named(id) => {
                for (index, part) in ty.children().enumerate() {
                    if summaries.has_pin_source(id, PinSource::Parameter(index)) {
                        pending.push(part);
                    }
                }
            }
            _ => {}
        }
    }
    found
}
