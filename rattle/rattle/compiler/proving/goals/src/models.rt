// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types that have an impl of `Model`.

use base::ItemId;
use std::collections::BTreeSet;
use types::{ClosedItems, Head, KindRef, LangItem};

pub fn find_all(items: ClosedItems<'_>) -> BTreeSet<ItemId> {
    let (model, mut all) = (items.get().lang(LangItem::Model), BTreeSet::new());
    for item in items.all() {
        if let KindRef::Impl(it) = item.kind()
            && let Head::Named(id) = it.self_ty().head()
            && it.trait_of().is_some_and(|of| model == Some(of.id()))
        {
            all.insert(id);
        }
    }
    all
}
