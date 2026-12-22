// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function's new code doesn't depend on which thread makes it, or on what that thread made
//! before.

use crate::versions::shelf_of;
use base::ItemId;
use limits::CompilationConfig;
use mir::PackedFunction;
use specializer::{Library, Policy, Session};
use specializer_programs::Program;
use std::collections::HashMap;

type Made = HashMap<ItemId, PackedFunction>;

pub fn agree(program: &Program, policy: Policy) -> bool {
    let shelf = shelf_of(program);
    let library = Library::new(&shelf, Vec::new(), CompilationConfig::default());
    let (forward, mut backward) = (library.own_ids(), library.own_ids().to_vec());
    backward.reverse();
    let (first, second) = backward.split_at(backward.len() / 2);

    let (mut at_once, mut in_halves) = (Made::new(), Made::new());
    let is_steady = add(&library, policy, forward, &mut at_once)
        && add(&library, policy, first, &mut in_halves)
        && add(&library, policy, second, &mut in_halves);
    is_steady
        && at_once.len() == in_halves.len()
        && at_once.iter().all(|(id, it)| has(&in_halves, *id, it))
}

/// Says whether what was made before comes out the same.
fn add(library: &Library<'_, '_>, policy: Policy, ids: &[ItemId], made: &mut Made) -> bool {
    let mut session = Session::new(ItemId::root("floor"), library, policy);
    let mut is_steady = true;
    for &id in ids {
        if let Ok(mut written) = session.function(id) {
            is_steady &= keep(made, id, written.pack());
        }
        while let Some(instance) = session.next_instance() {
            if let Ok(mut written) = session.write() {
                is_steady &= keep(made, instance.id, written.pack());
            }
        }
    }
    is_steady
}

fn keep(made: &mut Made, id: ItemId, function: PackedFunction) -> bool {
    let is_steady = !made.contains_key(&id) || has(made, id, &function);
    made.insert(id, function);
    is_steady
}

fn has(made: &Made, id: ItemId, function: &PackedFunction) -> bool {
    made.get(&id).is_some_and(|it| it.is_same(function))
}
