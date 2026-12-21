// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An item that a step made, with what adding it needs.

use crate::definitions::Home;
use crate::definitions::index::Listing;
use base::ItemId;
use types::Item;

#[derive(Drop)]
pub(crate) struct Made<'s> {
    pub(crate) id: ItemId,
    pub(crate) item: Item,
    pub(crate) home: Home,
    pub(crate) file: crate::collect::FileId,
    pub(crate) source: syntax::ItemIn<'s>,
    pub(crate) listing: Option<Listing>,
    ghost has_id: { id ≡ item.path.id },
}
