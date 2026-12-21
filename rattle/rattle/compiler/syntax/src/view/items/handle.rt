// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds an item again from its handle.

use crate::view::List;
use crate::view::items::{Item, ItemKind};

/// Names an item without borrowing its file. `File::find_item` gives the item back.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ItemHandle {
    pub(super) index: usize,
}

impl ItemHandle {
    pub(crate) fn find_in<'a>(self, top: List<'a, Item<'a>>) -> Option<Item<'a>> {
        let mut items = top;
        // Each round goes one list deeper, so there are fewer rounds than nodes.
        for _ in 0..top.first.tree.nodes.len() {
            if let Some(place) = self.index.checked_sub(items.first.index) {
                return items.get(place);
            }
            items = match self.holder_in(items)?.kind() {
                ItemKind::Trait(it) => it.members,
                ItemKind::Impl(it) => it.members,
                ItemKind::Extern { items, .. } => items,
                ItemKind::Module { items, .. } => items?,
                _ => return None,
            };
        }
        None
    }

    /// An item's members lie before its own children, and after those of the items before it.
    fn holder_in<'a>(self, items: List<'a, Item<'a>>) -> Option<Item<'a>> {
        let mut low = 0;
        let mut high = items.len();
        while low < high {
            let middle = low + (high - low) / 2;
            if items.element(middle).node().node().first_child <= self.index {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        items.get(low)
    }
}
