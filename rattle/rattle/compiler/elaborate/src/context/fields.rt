// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a type's definition shows of its fields.

ghost { from Rattle.elaborate.specs.Internal.Typing use InTable };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use types::{Definition, Field, ProofView, Table};

pub(crate) fn field_of(it: &Definition, variant: u32, index: u32) -> Option<&Field> {
    it.variants()
        .get(variant as usize)?
        .fields()
        .get(index as usize)
}

pub(crate) fn is_just_its_fields(it: &Definition) -> bool {
    it.body().is_none()
        && !it.has_written_drop()
        && it.proof_view() != ProofView::Custom
        && !hides_fields(it)
}

pub(crate) fn hides_fields(it: &Definition) -> bool {
    // A future has no variant, since all of it is hidden.
    match it.variants().first() {
        Some(only) => !it.is_enum() && only.has_hidden_fields(),
        None => !it.is_enum(),
    }
}

pub(crate) fn has_pinned_field(it: &Definition) -> bool {
    for variant in it.variants() {
        for field in variant.fields() {
            if field.is_pinned() {
                return true;
            }
        }
    }
    false
}

pub(crate) fn has_discriminants(table: &Table, it: &Definition) -> bool
    ensures { IsTrue result → All (λ x. InTable table.now x.1) it.now.discriminants }
{
    let written = it.discriminants();
    for index in 0..written.len() {
        if !table.has(written[index].1) {
            return false;
        }
    }
    true
}
