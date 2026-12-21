// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Pinning a variable asks whether it is `Unpin` before lifetimes are known, and a yes then has to hold. So
//! a type doesn't get it from a `pin` field whose impl picks lifetimes.

ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits, HasTraits };
ghost { from Rattle.types.specs.Table use Has };

use crate::Definitions;
use base::ItemId;
use traits::proved::is_narrow;
use types::{Head, Item, ItemKind, Items, LangItem, Lifetime, Outlives, Table, Ty};

pub(super) fn is_pin_field(item: &Item, ty: Ty) -> bool {
    let ItemKind::Type(definition) = item.kind() else {
        return false;
    };
    definition.variants().iter().any(|variant| {
        variant
            .fields()
            .iter()
            .any(|field| field.is_pinned() && field.ty() == ty)
    })
}

/// Whether an impl may give the marker to a type with this head.
pub(super) fn has_usable_impl(
    definitions: &Definitions,
    marker: ItemId,
    head: Head,
    is_pinned: bool,
) -> bool
    requires { HasTraits definitions.now.items }
{
    let (items, impls) = (definitions.items(), definitions.impls(Some(marker), head));
    if is_pinned && items.lang(LangItem::Unpin) == Some(marker) {
        for &id in impls.as_slice() {
            if picks_lifetimes(items, items.present(id)) {
                return false;
            }
        }
    }
    !impls.is_empty()
}

fn picks_lifetimes(items: &Items, item: &Item) -> bool
    requires { HasItsTraits items.now item.now }
{
    let table = item.own_table();
    if let Some((_, header)) = items.header_bound(item)
        && is_narrow(table, header)
    {
        return true;
    }
    for index in 0..item.generics().parameters().len() {
        if let Some((_, bound)) = items.parameter_bound(item, index)
            && names_static(table, bound)
        {
            return true;
        }
    }
    item.generics().outlives().iter().any(
        |it| !matches!(it, Outlives::Type(_, Lifetime::Declared(_))),
    )
}

fn names_static(table: &Table, ty: Ty) -> bool
    requires { Has table.now ty }
{
    table.any_part(
        ty,
        |part| table.lifetimes_at(part).contains(&Lifetime::Static),
    )
}
