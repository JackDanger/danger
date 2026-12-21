// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types that hold themselves, directly or through others.

use base::ItemId;
use statements::Summaries;
use std::collections::BTreeSet;
use types::{ClosedItems, KindRef};

pub fn find_all(items: ClosedItems<'_>, summaries: &Summaries) -> BTreeSet<ItemId> {
    let mut all = BTreeSet::new();
    for item in items.all() {
        if let KindRef::Type(ty) = item.kind()
            && (statements::has_recursive_reader(summaries, ty) || summaries.is_unseen(ty.id()))
        {
            all.insert(ty.id());
        }
    }
    all
}
