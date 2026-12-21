// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The impl that a function is in.

ghost { from Rattle.elaborate.specs.Internal.Typing use IsOwner };
ghost { from Rattle.types.specs.Known use IsImpl, IsIn };
ghost { from RattleLemmas.Options use IfSome };

use base::ItemId;
use types::{Head, Impl, Item, ItemKind, Items, LangItem, Owner};

#[derive(Clone, Copy)]
pub(crate) struct OwnImpl<'a> {
    pub(crate) item: &'a Item,
    pub(crate) header: &'a Impl,
    /// Its trait, if the compiler knows that.
    pub(crate) lang: Option<LangItem>,
}

pub(crate) fn owner_of<'a>(items: &'a Items, item: &Item) -> Option<OwnImpl<'a>>
    requires { IsIn items.now item.now }
    ensures { IfSome result (IsOwner items.now) }
{
    if let ItemKind::Function(signature) = item.kind()
        && let Owner::Impl(owner) = signature.owner()
    {
        return Some(own_impl(items, owner));
    }
    None
}

fn own_impl<'a>(items: &'a Items, id: ItemId) -> OwnImpl<'a>
    requires { IsImpl items.now id }
    ensures { IsOwner items.now result }
{
    let (item, header, mut lang) = (items.known(id), items.known_impl(id), None);
    if let Some(bound) = header.implements()
        && let Head::Bound { trait_id, .. } = item.table().head_at(bound)
    {
        lang = items.known(trait_id).lang();
    }
    OwnImpl { item, header, lang }
}
