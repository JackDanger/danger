// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each type's impls of `Copy`.

use crate::{Group, Groups, at_levels, linking};
use antt::Term;
use base::ItemId;
use statements::list;
use std::collections::BTreeMap;
use types::{ClosedItems, ImplRef, Item, ItemRef, KindRef, Level};

#[derive(Drop)]
pub struct Markers<'a> {
    pub items: Vec<ItemRef<'a>>,
    /// The `Copy` impl of another crate's type with private fields.
    pub hidden_copy: Option<ImplRef<'a>>,
}

impl<'a> Markers<'a> {
    fn none() -> Self {
        Markers {
            items: Vec::new(),
            hidden_copy: None,
        }
    }

    fn add(&mut self, marker: ItemRef<'a>, hides_fields: bool) {
        // The logic proves `Copy` at any arguments, so the first impl serves for all.
        if !self.items.is_empty() {
            return;
        }

        self.items.push(marker);
        if hides_fields
            && let KindRef::Impl(it) = marker.kind()
        {
            self.hidden_copy = Some(it);
        }
    }

    /// At these of the type's levels, which have this number.
    pub fn add_groups(&self, number: u64, levels: &[Level], groups: &mut Groups) {
        for marker in &self.items {
            let uses = at_levels(marker_uses(*marker), levels);
            groups.push((Group::Marker(marker.id(), number), uses));
        }
        if let Some(copy) = self.hidden_copy {
            let part = |name: &str| at_levels(cite(copy.item().get(), name), levels);
            let both = vec![
                quote::cite("RattleGenerated", "Copying", "held_uses").apply(part("held")),
                linking("held_law_uses").apply(part("held_laws")),
            ];
            groups.push((
                Group::Held(copy.id(), number),
                linking("joined").apply(list(both)),
            ));
        }
    }
}

pub fn marker_uses(marker: ItemRef<'_>) -> Term {
    cite(marker.get(), "uses")
}

pub fn find_all<'a>(items: ClosedItems<'a>, krate: &str) -> BTreeMap<ItemId, Markers<'a>> {
    let mut all: BTreeMap<ItemId, Markers<'a>> = BTreeMap::new();
    for item in items.all() {
        if let Some(ty) = statements::copied_type(item) {
            let hides_fields = item.krate() != krate && statements::has_held_types(item);
            let mut markers = all.remove(&ty.id()).unwrap_or(Markers::none());
            markers.add(item, hides_fields);
            all.insert(ty.id(), markers);
        }
    }
    all
}

pub fn cite(marker: &Item, part: &str) -> Term {
    statements::Library::Contracts.cite(marker, part)
}
