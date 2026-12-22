// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type with no lifetime may still hold a `&'static mut` or a `dyn`, whose values have last values in them.

use crate::terms::forms::lang_of;
use crate::terms::instances::Type;
use crate::walks::Pending;
use base::ItemId;
use types::{Access, Head, HeadRef, LangItem, ProofView, TypeRef};

/// Whether the type leads to one of those, or to another crate's private fields.
pub(super) fn may_hide_last_values<'a>(whole: &Type<'a>) -> bool {
    let (mut parts, mut seen, mut fields) = (Pending::of(whole.clone()), Vec::new(), Vec::new());
    while let Some(ty) = parts.next() {
        if !add_fields(ty.named, &mut seen, &mut fields) {
            return true;
        }
        parts.enter(ty.parts.clone());
    }

    while let Some(field) = fields.pop() {
        if may_borrow_mutably(field) || !add_fields(field.head_ref(), &mut seen, &mut fields) {
            return true;
        }
        if !matches!(field.head(), Head::Pointer { .. } | Head::Function { .. }) {
            for part in field.children() {
                fields.push(part);
            }
        }
    }
    false
}

/// Gives whether they are all known.
fn add_fields<'a>(
    head: HeadRef<'a>,
    seen: &mut Vec<ItemId>,
    fields: &mut Vec<TypeRef<'a>>,
) -> bool {
    let HeadRef::Named(it) = head else {
        return !matches!(head, HeadRef::Plain(Head::Dyn));
    };
    if is_read_by_arguments(head) || seen.contains(&it.id()) {
        return true;
    }

    seen.push(it.id());
    for (variant, mut types) in it.variants() {
        if variant.has_hidden_fields() {
            return false;
        }
        fields.append(&mut types);
    }
    true
}

/// A slice, a string or a type that defines what it owns. Its value shows none of its fields.
fn is_read_by_arguments(head: HeadRef<'_>) -> bool {
    matches!(
        lang_of(head),
        Some(LangItem::RefSlice | LangItem::MutSlice | LangItem::RefStr)
    ) || matches!(head, HeadRef::Named(it) if it.get().proof_view() == ProofView::Custom)
}

fn may_borrow_mutably(ty: TypeRef<'_>) -> bool {
    let head = ty.head_ref();
    if is_read_by_arguments(head) {
        let is_shared = matches!(lang_of(head), Some(LangItem::RefSlice | LangItem::RefStr));
        return !is_shared && !ty.lifetimes().is_empty();
    }
    matches!(ty.head(), Head::Reference(Access::Unique | Access::Pinned))
}
