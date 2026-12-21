// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drops what only a pointer to a function needs, if the function is only called.
//!
//! That is its descriptor, its recipe and its thunk. The runtime writes each descriptor as the program starts.

use crate::add_part;
use base::ItemId;
use object::{Batch, Object, Symbol};
use pool::Pool;
use std::collections::HashSet;

pub fn without_pointees(objects: &[Object], pool: &Pool) -> Vec<Object> {
    let found = pool.map(objects, |object| Found::in_object(object));
    let mut unnamed = HashSet::new();
    'described: for it in &found {
        unnamed.extend(it.described.iter().copied());
    }
    'named: for it in &found {
        for id in &it.named {
            unnamed.remove(id);
        }
    }

    pool.map(objects, |object| {
        let mut parts = Vec::new();
        for batch in object.batches() {
            add_needed(batch, &unnamed, &mut parts);
        }
        Object::from_batches(parts, object.imports().to_vec())
    })
}

fn pointee_of(symbol: Symbol) -> Option<ItemId> {
    match symbol {
        Symbol::Recipe(id) | Symbol::Thunk(id) | Symbol::Descriptors(id) => Some(id),
        _ => None,
    }
}

#[derive(Drop)]
struct Found {
    /// Only a function with no generic arguments has a descriptor. The start code names other items' recipes.
    described: Vec<ItemId>,
    /// A function's three name each other, which doesn't count. An import does, as the linker checks it.
    named: Vec<ItemId>,
}

impl Found {
    fn in_object(object: &Object) -> Found {
        let (mut described, mut named) = (Vec::new(), Vec::new());
        'imports: for import in object.imports() {
            named.extend(pointee_of(import.symbol()));
        }
        'batches: for batch in object.batches() {
            'definitions: for definition in batch.definitions() {
                if let Symbol::Descriptors(id) = definition.symbol() {
                    described.push(id);
                }
                let (own, contents) = (pointee_of(definition.symbol()), definition.contents());
                'relocations: for it in contents.relocations() {
                    named.extend(pointee_of(it.target()).filter(|id| own != Some(*id)));
                }
                'pointers: for it in contents.pointers() {
                    named.extend(pointee_of(it.target()).filter(|id| own != Some(*id)));
                }
            }
        }
        Found { described, named }
    }
}

fn add_needed(batch: &Batch, unnamed: &HashSet<ItemId>, parts: &mut Vec<Batch>) {
    let (definitions, mut start) = (batch.definitions(), 0);
    for position in 0..definitions.len() {
        if pointee_of(definitions[position].symbol()).is_some_and(|id| unnamed.contains(&id)) {
            add_part(batch, start, position, parts);
            start = position + 1;
        }
    }
    add_part(batch, start, definitions.len(), parts);
}
