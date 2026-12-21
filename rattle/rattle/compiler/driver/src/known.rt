// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Looks up what name resolution has named. No contract says that it is there, so this is tested.

ghost { from Rattle.types.specs.Known use IsIn, IsItem };
ghost { from RattleLemmas.Results use IfOk };

use crate::error::{Error, Failure, Rule};
use crate::scope::Scope;
use base::ItemId;
use types::{Item, Items};

pub fn found(items: &Items, id: ItemId) -> Result<&Item, Failure> {
    match items.find(id) {
        Some(item) => Ok(item),
        None => Err(unknown(id)),
    }
}

/// The items also have to be closed.
pub fn known(items: &Items, id: ItemId) -> Result<&Item, Failure>
    ensures item { IfOk result λ it. IsIn items.now it.now × (it.now.path.id ≡ id) }
    ensures id { IfOk result λ _. IsItem items.now id }
{
    match items.find_known(id) {
        Some(item) if items.is_closed() => Ok(item),
        _ => Err(unknown(id)),
    }
}

/// An item of a scope whose items are closed.
#[derive(Clone, Copy)]
pub struct Known<'a> {
    scope: &'a Scope,
    item: &'a Item,
    ghost is_in: { IsIn scope.now.definitions.items item.now },
}

impl<'a> Known<'a> {
    pub fn find(scope: &'a Scope, id: ItemId) -> Result<Self, Failure> {
        let item = known(scope.definitions.items(), id)?;
        Ok(Known { scope, item })
    }

    pub fn scope(self) -> &'a Scope
        ensures { result.now ≡ self.scope.now }
    {
        self.scope
    }

    pub fn item(self) -> &'a Item
        ensures { IsIn self.scope.now.definitions.items result.now }
    {
        self.item
    }
}

fn unknown(id: ItemId) -> Failure {
    Failure::at_item(id, Error::Internal(Rule::IdsAreItems))
}
