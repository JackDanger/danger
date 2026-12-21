// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A public static that holds a cell. Its crate proves a law that it can be borrowed, so no other crate needs to
//! see inside it. `logic/typing/src/Cells.antt` has the rules.

use crate::cells::{has_a_cell, of_cells};
use crate::{Declared, Group, Library, Plan, Use, Uses, linking, mentions};
use antt::Term;
use base::ItemId;
use mir::{Declaration, PackedDeclaration, Static};
use quote::quote_id;
use types::{ItemKind, Items};

/// A law can't own a function pointer, since only a borrower has that function's permissions.
pub fn can_be_lent(items: &Items, id: ItemId, mir: &PackedDeclaration) -> bool {
    let (Some(item), Declaration::Static(Static { initial, .. })) = (items.find(id), mir.get())
    else {
        return false;
    };
    if !item.is_public() || !matches!(item.kind(), ItemKind::Static(_)) || !has_a_cell(items, mir) {
        return false;
    }

    let mut pointees = Vec::new();
    mentions::in_constant(initial, &mut pointees);
    pointees.is_empty()
}

impl<'a> Plan<'a> {
    /// Whether it is one of the crate's own that has the law.
    pub fn lends(&self, id: ItemId) -> bool {
        matches!(self.mir_with_cells(id), Some(mir) if can_be_lent(self.items(), id, mir))
    }

    /// Of `λ D. name`, which each crate that has the law defines among its own goals.
    pub fn lent_type_name(&self, it: &Declared) -> String {
        format!("{}-type-in-{}", it.name(), it.krate())
    }

    pub fn lent_type(&self, it: &Declared) -> Term {
        Library::Goals.cite(self.krate(), &self.lent_type_name(it))
    }

    /// An item of the logic, at the static's id and type.
    pub fn at_lent(&self, head: &str, it: &Declared) -> Term {
        of_cells(head)
            .apply(quote_id(it.id()))
            .apply(self.lent_type(it))
    }

    pub fn lent_use(&self, it: &Declared) -> (Use, Term) {
        (Use::Lent(it.id()), self.at_lent("lent_use", it))
    }

    /// The proof of the law assumes only other crates' laws.
    pub fn uses_for_lending(&self, id: ItemId) -> Uses {
        let mut uses = self.static_uses(id);
        uses.retain(|it| matches!(it.0, Use::Ownership(_) | Use::ReadOnly(_)));
        uses.append(&mut self.first_uses(&[id]));
        uses
    }

    /// The logic's list of those.
    pub fn define_lending_uses(&self, id: ItemId) -> Term {
        let linked = vec![(Group::Linked, linking("linked_uses"))];
        self.uses_term(self.uses_for_lending(id), linked)
    }
}
