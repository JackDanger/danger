// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Telling that the items are as they were during an earlier borrow.

ghost { from Rattle.types.specs.Closure.Closed use IsClosed };
ghost { from Rattle.types.specs.Layout.Lookup use item_at };
ghost { from RattleLemmas.Options use IfSome };

use super::Items;
use super::layered::LayeredIndex;
use super::shared::Shared;
use super::changes::Changes;
use crate::{Item, Library};
use base::{ItemId, Snapshot};
use std::sync::Arc;

/// The items as they were closed. It has no bytes, so only its address tells it from another.
#[derive(Drop)]
pub(crate) struct Stamp {
    libraries: Snapshot<Vec<Arc<Library>>>,
    shared: Snapshot<Shared>,
    added: Snapshot<Vec<Item>>,
    by_id: Snapshot<LayeredIndex>,
    by_lang: Snapshot<[Option<ItemId>; 256]>,
}

impl Items {
    ghost { from Rattle.types.specs.Internal.Stamp use stamped };

    pub(super) fn mark_closed(&mut self)
        requires { IsClosed self.old }
        ensures value { self.new ≡ record self.old { is_checked = true } }
        ensures closed { IsClosed self.new }
        ensures same { (id : ℕ) → item_at self.new id ≡ item_at self.old id }
    {
        self.changes = Changes::none_since(self.new_stamp());
    }

    fn new_stamp(&self) -> Arc<Stamp>
        ensures { stamped (result) ≡ record self.now { is_checked = true } }
    {
        Arc::new(Stamp {
            libraries: Snapshot::of(&self.libraries),
            shared: Snapshot::of(&self.shared),
            added: Snapshot::of(&self.added),
            by_id: Snapshot::of(&self.by_id),
            by_lang: Snapshot::of(&self.by_lang),
        })
    }

    /// It is `None` if they have changed since they were closed.
    pub(crate) fn stamp(&self) -> Option<&Arc<Stamp>>
        ensures { IfSome result λ it. stamped (it.now) ≡ self.now }
    {
        if self.changes.are_known {
            self.changes.stamp.as_ref()
        } else {
            None
        }
    }
}
