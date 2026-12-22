// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.resolve.specs.Arities use IsFlawless };
ghost { from Rattle.resolve.specs.Rounds use IsOf };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has };

use super::arity::{definition_in, open};
use super::contents::contents_so_far;
use super::fields_of;
use crate::inferred::Known;
use crate::inferred::drop_use::use_so_far;
use types::{DropUse, Head, Item, Items, LangItem, Ty};
use walk::Preorder;

/// See `Contents::is_plain`.
pub(super) fn has_plain_fields(items: &Items, known: &Known<'_>, item: &Item) -> bool
    requires known { IsOf items.now known.now }
    requires item { IsFlawless items.now item.now }
{
    let definition = definition_in(item);
    if definition.is_enum()
        || definition.has_destructor()
        || item.lang() == Some(LangItem::NonNull)
        // It holds a value of an argument that its drop ignores.
        || item.lang() == Some(LangItem::ManuallyDrop)
    {
        return false;
    }

    let mut walk = Preorder::over(&fields_of(item));
    while let Some(ty) = walk.next() {
        if !enter_if_plain(items, known, item, ty, &mut walk) {
            return false;
        }
    }
    true
}

fn enter_if_plain(
    items: &Items,
    known: &Known<'_>,
    item: &Item,
    ty: Ty,
    walk: &mut Preorder<Ty>,
) -> bool
    requires known { IsOf items.now known.now }
    requires item { IsFlawless items.now item.now }
    requires has { Has item.now.table ty }
    requires walk { HasAll item.now.table walk.old }
    ensures { HasAll item.now.table walk.new }
{
    let (head, lifetimes, parts) = open(item, ty);
    match head {
        Head::Parameter(_) | Head::Scalar(_) | Head::Pointer { .. } => {}
        Head::Number(_) | Head::Uncomputed(..) => {}
        Head::Array | Head::Tuple => walk.enter(parts),
        Head::Named(id) if contents_so_far(items, known, id).is_plain => {
            // A type holds no value of an argument that its drop ignores.
            for index in 0..parts.len() {
                if use_so_far(items, known, id, lifetimes.len() + index) != DropUse::Ignores {
                    walk.push(parts[index]);
                }
            }
        }
        _ => return false,
    }
    true
}
