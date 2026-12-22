// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A header keeps a built-in witness of `Drop` as the solver finds it, but a body names the
//! library's impl instead. A type that holds such a witness has to get one term from both.

ghost { from Rattle.lower.specs.BuiltIn use in_core_ops, tuple_drop };
ghost { from Rattle.lower.specs.Internal.Erasures.Erasing use known_by };
ghost { from Rattle.lower.specs.Terms use is_by_copy, library_arguments, library_impl };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Quantifiers use All };

use crate::Context;
use base::{ItemId, SmallVec};
use limits::MAX_BUILT_IN_PARTS;
use types::{Access, Head, LangItem, Table, Ty};

/// The library's impl for a built-in witness with these parts.
#[inline(never)]
pub(crate) fn library_impl(
    cx: &Context<'_>,
    table: &Table,
    trait_id: ItemId,
    parts: &[Ty],
) -> Option<ItemId>
    requires { All (Has table.now) parts.now }
    ensures { result ≡ library_impl (known_by cx.now) table.now trait_id parts.now }
{
    let &ty = parts.first()?;
    if cx.items.lang(LangItem::Drop)? != trait_id {
        return None;
    }

    let head = table.head_at(ty);
    match head {
        Head::Reference(Access::Unique) => cx.items.lang(LangItem::DropForMut),
        Head::Reference(Access::Pinned) => if_present(cx, in_core_ops("impl-Drop-for-a-pin-mut-T")),
        Head::Tuple => if_present(cx, tuple_drop(table.children_at(ty).len())?),
        Head::Array => if_present(cx, in_core_ops("impl-Drop-for-T-N")),
        _ if is_by_copy(head, parts.len()) => cx.items.lang(LangItem::DropForCopy),
        _ => None,
    }
}

fn is_by_copy(head: Head, part_count: usize) -> bool
    ensures { result ≡ is_by_copy head part_count }
{
    match head {
        Head::Scalar(_) | Head::Never | Head::Pointer { .. } | Head::Function { .. } => true,
        Head::Reference(access) => matches!(access, Access::Shared),
        // Any other type's witness has one of `Copy`, if it is by that rule.
        _ => part_count > 1,
    }
}

/// That impl's arguments.
pub(crate) fn library_arguments(table: &Table, parts: &[Ty]) -> SmallVec<Ty>
    requires { All (Has table.now) parts.now }
    ensures { result ≡ library_arguments table.now parts.now }
{
    let [ty, witnesses @ ..] = parts else {
        return SmallVec::new();
    };
    match table.head_at(*ty) {
        Head::Reference(Access::Unique | Access::Pinned) => SmallVec::from_slice(table.children_at(
            *ty,
        )),
        Head::Tuple | Head::Array => {
            let mut arguments = SmallVec::from_slice(table.children_at(*ty));
            arguments.extend_from_slice(witnesses);
            arguments
        }
        _ => SmallVec::from_slice(&[*ty]),
    }
}

fn if_present(cx: &Context<'_>, id: ItemId) -> Option<ItemId>
    ensures { result ≡ cond ((known_by cx.now).has_item id) (Some id) None }
{
    if cx.items.find(id).is_some() {
        Some(id)
    } else {
        None
    }
}

fn tuple_drop(arity: usize) -> Option<ItemId>
    ensures { result ≡ tuple_drop arity }
{
    if 0 < arity && arity <= MAX_BUILT_IN_PARTS as usize {
        Some(types::tuple_drop(arity))
    } else {
        None
    }
}

/// An impl is named by the words of its header. `tests/language/held_impls` checks these names.
pub(crate) fn in_core_ops(name: &str) -> ItemId
    ensures { result ≡ in_core_ops name.now }
{
    ItemId::root("core").child("ops").child(name)
}
