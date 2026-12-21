// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Taking `Send` and `Sync` on trust, where only a function's body could show them.
//!
//! Each such answer is a built-in witness with no parts. Whoever asks for trust has to test those, as the
//! crate `held` does.

use crate::solver::Solver;
use base::ItemId;
use types::{Head, Item, ItemKind, Items, Origin};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Trust {
    Nothing,
    /// The futures and the returned `impl Trait`s of the item's own crate.
    Hidden,
    /// Those, and each parameter and associated type.
    Parameters,
}

impl Trust {
    /// An impl stores the witnesses of its associated types, so they are tested with it.
    pub(crate) fn in_header(item: &Item) -> Trust {
        match item.kind() {
            ItemKind::Impl(_) => Trust::Hidden,
            _ => Trust::Nothing,
        }
    }
}

/// Whether it is a future or a returned `impl Trait` of this item's crate.
pub fn is_hidden_in(items: &Items, item: &Item, head: Head) -> bool {
    if let Head::Named(id) = head {
        return matches!(items.find(id), Some(named) if is_hidden(named) && named.krate() == item.krate());
    }
    matches!(head, Head::AsyncBlock(_))
}

fn is_hidden(item: &Item) -> bool {
    matches!(item.kind(), ItemKind::Type(it) if matches!(it.origin(), Origin::Coroutine(_) | Origin::Opaque(_)))
}

impl Solver<'_> {
    /// A returned type that promises the marker has an impl of it.
    pub(crate) fn trusts(&self, marker: ItemId, head: Head) -> bool {
        match (self.trust, head) {
            (Trust::Nothing, _) => false,
            (_, Head::Parameter(_) | Head::Part(_)) => self.trust == Trust::Parameters,
            _ => {
                is_hidden_in(self.items, self.item, head)
                    && !self.impls.has_for_head(self.items, marker, head)
            }
        }
    }

    pub fn set_trust(&mut self, trust: Trust)
        ensures {
            (self.new.items.now ≡ self.old.items.now) × (self.new.assumed ≡ self.old.assumed)
        }
    {
        self.trust = trust;
    }
}
