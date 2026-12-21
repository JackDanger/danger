// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The layouts behind other crates' private fields. Contracts leave out a hidden type's, but a first value was
//! computed from them. So the goal about that value imports them, and no other does.

use crate::{Plan, Use, Uses, linking, mentions};
use base::ItemId;
use mir::{Declaration, PackedDeclaration, Ty, TypeDefinition};
use quote::{quote_id, quote_type_definition};
use std::collections::BTreeSet;

pub(super) fn scalar_fields(mir: &PackedDeclaration) -> Vec<bool> {
    let mut all = Vec::new();
    if let Declaration::Type(TypeDefinition { variants, .. }) = mir.get() {
        for fields in variants {
            for ty in fields {
                all.push(!matches!(ty, Ty::Unit | Ty::RawPointer | Ty::Term(_)));
            }
        }
    }
    all
}

impl<'a> Plan<'a> {
    /// A field of this struct that is a number or a reference, even if it is private.
    pub fn scalar_field(&self, id: ItemId) -> Option<usize> {
        let is_scalar = self.declared.get(&id)?.is_scalar.as_slice();
        for index in 0..is_scalar.len() {
            if is_scalar[index] {
                return Some(index);
            }
        }
        None
    }

    /// Takes a declaration from a codegen interface.
    pub fn add_layout(&mut self, id: ItemId, mir: &PackedDeclaration) {
        if matches!(mir.get(), Declaration::Type(_)) {
            self.layouts.insert(id, mir.clone());
        }
    }

    /// Adds those that a static or a type leads to.
    pub(crate) fn add_unseen_layouts(&self, from: ItemId, uses: &mut Uses) {
        let mut listed = BTreeSet::new();
        for (it, _) in uses.iter() {
            listed.insert(*it);
        }

        let (mut pending, mut seen) = (self.reached_from(vec![from]), BTreeSet::new());
        while let Some(id) = pending.pop() {
            let Some(mir) = self.layouts.get(&id) else {
                continue;
            };
            // A proof is for any definition of an opaque type.
            if !seen.insert(id) || statements::is_opaque(self.items, id) {
                continue;
            }

            if let Declaration::Type(TypeDefinition { generics, .. }) = mir.get() {
                mentions::in_generics(generics, &mut pending);
            }
            if !listed.contains(&Use::Layout(id))
                && let Declaration::Type(it) = mir.get()
            {
                let term = linking("mir_type").apply(quote_id(id));
                uses.push((Use::Layout(id), term.apply(quote_type_definition(it))));
            }
        }
    }
}
