// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Recipes that are there, and that the program doesn't need. The theorem doesn't rely on this.

use crate::{Unit, pointed};
use base::ItemId;
use mir::{Declaration, PackedDeclaration};
use std::collections::{HashMap, HashSet};

/// What such a recipe leads to may be missing. `pending` is needed, and has what the scopes name.
#[never_panics]
pub(crate) fn recipes(
    crates: &[Unit],
    with_tables: &HashSet<u64>,
    mut pending: Vec<ItemId>,
) -> Vec<ItemId> {
    let mut left = HashMap::new();
    'crates: for unit in crates {
        'functions: for named in unit.functions() {
            if with_tables.contains(&named.id().to_bits()) {
                pointed::add_heads(named.item().get().generics.terms, &mut pending);
            }
        }
        'declarations: for named in unit.declarations() {
            add_static(named.item(), &mut pending);
            if has_recipe(named.item()) {
                left.insert(named.id().to_bits(), named.item());
            }
        }
    }

    'needed: while let Some(id) = pending.pop() {
        if let Some(declaration) = left.remove(&id.to_bits()) {
            add_listed(declaration, &mut pending);
        }
    }
    let mut unneeded = Vec::with_capacity(left.len());
    'unneeded: for id in left.keys() {
        unneeded.push(ItemId::from_bits(*id));
    }
    unneeded
}

#[never_panics]
pub(crate) fn add_static(declaration: &PackedDeclaration, out: &mut Vec<ItemId>) {
    if let Declaration::Static(it) = declaration.get() {
        pointed::add_static_heads(&it, out);
        pointed::add_constant(&it.initial, out);
    }
}

#[never_panics]
fn has_recipe(declaration: &PackedDeclaration) -> bool {
    matches!(
        declaration.get(),
        Declaration::Type(_) | Declaration::Impl(_)
    )
}

#[never_panics]
pub(crate) fn add_listed(declaration: &PackedDeclaration, out: &mut Vec<ItemId>) {
    match declaration.get() {
        Declaration::Type(it) => pointed::add_heads(it.generics.terms, out),
        Declaration::Impl(it) => pointed::add_heads(it.generics.terms, out),
        _ => {}
    }
}
