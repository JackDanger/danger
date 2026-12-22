// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A crate as the optimizer leaves it, for the tests beside this one.

#![targets("x86_64-linux")]

use base::ItemId;
use codegen::Named;
use mir::PackedFunction;
use mir_library::{Bodies, Defined, Hint, Library, Source, Visible};
use mir_optimizer::{Budget, rewrite};
use pool::Pool;
use rewrite::Missed;
use std::collections::HashMap;

/// Gives the crate's items in their order, and then the instances that they reach.
pub fn optimize(
    crate_id: ItemId,
    own: &Bodies,
    library: &Library<'_>,
    budget: Budget,
    pool: &Pool,
) -> Bodies {
    let rewritten = rewrite(crate_id, own, library.lend(), library.lend(), budget, pool);
    let mut changed = HashMap::new();
    for it in rewritten.changed() {
        changed.insert(it.id().to_bits(), it);
    }

    let (mut functions, mut mentioned) = (Vec::new(), Vec::new());
    for function in own.functions() {
        match changed.remove(&function.id.to_bits()) {
            Some(it) => functions.push(defined(it, &mut mentioned)),
            None => functions.push(function.clone()),
        }
    }
    while let Some(id) = mentioned.pop() {
        if let Some(it) = changed.remove(&id.to_bits()) {
            functions.push(defined(it, &mut mentioned));
        }
    }
    Bodies::new(functions, own.declarations().to_vec(), own.roots().to_vec())
}

/// How many functions the passes refuse.
pub fn count_refused(
    crate_id: ItemId,
    own: &Bodies,
    library: &Library<'_>,
    budget: Budget,
    pool: &Pool,
) -> u32 {
    let rewritten = rewrite(crate_id, own, library.lend(), library.lend(), budget, pool);
    let mut count = 0u32;
    for it in rewritten.missed() {
        if it.1 == Missed::Refused {
            count = count.saturating_add(1);
        }
    }
    count
}

fn defined(changed: &Named<PackedFunction>, mentioned: &mut Vec<ItemId>) -> Defined {
    let function = Defined {
        id: changed.id(),
        name: changed.name().clone(),
        header: None,
        source: Some(Source::new(changed.item().clone(), Hint::UNMARKED)),
    };
    function.add_mentioned(Visible::All, mentioned);
    function
}
