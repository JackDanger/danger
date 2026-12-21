// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which of a crate's instances need code. Many have been inlined at every call.

use base::ItemId;
use codegen::Named;
use mir::PackedFunction;
use mir_library::Bodies;
use rewrite::Rewrite;
use std::collections::{HashMap, HashSet};

/// The crate's own functions, the exposed instances, and what they lead to among `functions`.
pub(crate) fn among(
    functions: &[Named<PackedFunction>],
    own: &Bodies,
    rewrite: &Rewrite,
) -> HashSet<ItemId> {
    let (mut pending, mut waiting) = (Vec::new(), HashMap::new());
    'own: for it in own.functions() {
        pending.push(it.id);
    }
    'exposed: for it in rewrite.exposed() {
        pending.push(it.id());
    }
    'functions: for it in functions {
        waiting.insert(it.id(), it.item());
    }

    let mut needed = HashSet::new();
    'search: while let Some(id) = pending.pop() {
        if let Some(function) = waiting.remove(&id) {
            needed.insert(id);
            pruning::add_function(function.get(), &mut pending);
        }
    }
    needed
}
