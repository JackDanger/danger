// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which crate may write an impl.

ghost { from Rattle.types.specs.Known use IsIn, IsTrait };
ghost { from Rattle.types.specs.Table use Has };

use crate::Error;
use crate::knowable::{counts_as_its_dyn, looks_through};
use base::ItemId;
use types::{Head, Item, Items, LangItem, Ty};

/// This rule ensures that two crates that don't know each other have no impls that overlap. Another
/// crate's trait needs one of this crate's types as an argument, with no bare parameter before it.
/// [`knowable`](crate::knowable) relies on it too.
pub(crate) fn check_orphan(
    items: &Items,
    item: &Item,
    trait_id: ItemId,
    header: Ty,
) -> Result<(), Error>
    requires item { IsIn items.now item.now }
    requires has { Has item.now.table header }
    requires is_trait { IsTrait items.now trait_id }
{
    if share_a_crate(item, items.known(trait_id)) {
        return Ok(());
    }

    let table = item.table();
    for &argument in table.children_at(header) {
        let mut ty = argument;
        while let Some(&pointee) = table.children_at(ty).first() {
            if !looks_through(items, item, trait_id, table.head_at(ty)) {
                break;
            }
            ty = pointee;
        }
        match table.head_at(ty) {
            Head::Named(id)
                if share_a_crate(item, items.known(id))
                    || (counts_as_its_dyn(items, items.known(id), trait_id)
                        && points_to_own_dyn(items, item, ty)) => {
                return Ok(());
            }
            Head::Dyn if is_own_dyn(items, item, ty) => return Ok(()),
            Head::Parameter(_) | Head::Part(_) | Head::Binding(_) => break,
            _ => {}
        }
    }
    Err(Error::Orphan)
}

/// Whether a type points to a `dyn` of one of the impl's own crate's traits.
fn points_to_own_dyn(items: &Items, item: &Item, ty: Ty) -> bool
    requires item { IsIn items.now item.now }
    requires has { Has item.now.table ty }
{
    matches!(item.table().children_at(ty), &[object] if is_own_dyn(items, item, object))
}

fn is_own_dyn(items: &Items, item: &Item, object: Ty) -> bool
    requires item { IsIn items.now item.now }
    requires has { Has item.now.table object }
{
    let table = item.table();
    for &bound in table.children_at(object) {
        if let (Head::Dyn, Head::Bound { trait_id, .. }) = (
            table.head_at(object),
            table.head_at(bound),
        )
            && share_a_crate(item, items.known(trait_id))
        {
            return true;
        }
    }
    false
}

pub(crate) fn share_a_crate(a: &Item, b: &Item) -> bool {
    a.krate() == b.krate()
}

/// Only core says which lanes and counts a vector can have, since MIR has no layout for others.
pub(crate) fn adds_a_vector(item: &Item, of: &Item) -> bool {
    matches!(
        of.lang(),
        Some(LangItem::SimdElement | LangItem::SupportedLaneCount)
    ) && !share_a_crate(item, of)
}
