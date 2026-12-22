// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which enums have a tag of their own.

ghost { from Rattle.lower.specs.Items use has_pin, has_pins, stored_tag };

use types::{Definition, Field, IntTy, Variant};

/// A pinned field promises nothing of its bytes, so the tag can't be in its niche.
pub(crate) fn stored_tag(definition: &Definition) -> Option<IntTy>
    ensures { result ≡ stored_tag definition.now }
{
    let (written, variants) = (definition.tag(), definition.variants());
    if written.is_some() || variants.len() < 2 || !has_pins(variants) {
        return written;
    }
    Some(if variants.len() <= 256 {
        IntTy::U8
    } else {
        IntTy::U32
    })
}

fn has_pins(variants: &[Variant]) -> bool
    ensures { result ≡ has_pins variants.now }
{
    for variant in variants {
        if has_pin(variant.fields()) {
            return true;
        }
    }
    false
}

fn has_pin(fields: &[Field]) -> bool
    ensures { result ≡ has_pin fields.now }
{
    for field in fields {
        if field.is_pinned() {
            return true;
        }
    }
    false
}
