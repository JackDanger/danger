// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding a function's own items without a scan.

ghost { from Rattle.std.specs.Collections.Hashed use referent as option_copied };
ghost { from Rattle.types.specs.Internal.LocalIndex use IndexesFrom, IsIndexOf };
ghost { from Rattle.types.specs.Views use has_id };
ghost { from RattleLanguage.Options use find };
ghost { from RattleLemmas.Options use IfSome };

use crate::Item;
use base::{ItemId, ItemIndex};

/// What `first_positions` gave. With none, look-ups scan.
#[derive(Clone, Copy)]
pub struct LocalIndex<'a> {
    /// One or none. An `Option` would split each proof about a `View` into two cases.
    positions: &'a [ItemIndex],
}

impl<'a> LocalIndex<'a> {
    #[inline]
    pub fn none() -> Self
        ensures { (local : _) → IsIndexOf result local }
    {
        LocalIndex { positions: &[] }
    }

    #[inline]
    pub fn new(positions: &'a ItemIndex) -> Self
        ensures { (local : _) → IndexesFrom positions.now local 0 → IsIndexOf result local }
    {
        LocalIndex {
            positions: std::slice::from_ref(positions),
        }
    }

    #[inline]
    pub(super) fn positions(self) -> Option<&'a ItemIndex>
        ensures {
            (local : _)
            → IsIndexOf self local
            → IfSome result λ it. IndexesFrom it.now local 0
        }
    {
        self.positions.first()
    }
}

/// Where each id comes first.
pub fn first_positions(local: &[Item]) -> ItemIndex
    ensures { IndexesFrom result local.now 0 }
{
    let (mut positions, mut start) = (ItemIndex::new(), local.len());
    while start > 0 {
        start -= 1;
        positions.insert(local[start].id(), start);
    }
    positions
}

#[inline]
pub(super) fn find_indexed<'a>(local: &'a [Item], index: &ItemIndex, id: ItemId) -> Option<&'a Item>
    requires { IndexesFrom index.now local.now 0 }
    ensures { option_copied result ≡ find (has_id id) local.now }
{
    local.get(index.get(id)?)
}
