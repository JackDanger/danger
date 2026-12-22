// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which copies an object declares for the program's start.

use codegen::{Named, Piece, Shared, asked_by};
use mir::PackedFunction;
use mir_library::Bodies;
use std::collections::{HashMap, HashSet};

pub(crate) fn to_declare<'a>(
    pieces: &[Piece],
    copies: &'a [Named<PackedFunction>],
    crates: &[Bodies],
) -> Vec<&'a Named<PackedFunction>> {
    let mut later = HashSet::new();
    if pieces.iter().any(|piece| piece.uses_copies()) {
        later = shared(pieces, crates).declared_later(pieces);
    }
    let mut now = Vec::new();
    for copy in copies {
        if !later.contains(&copy.id().to_bits()) {
            now.push(copy);
        }
    }
    now
}

/// It also follows the generic functions of other crates that the pieces ask for.
fn shared(pieces: &[Piece], crates: &[Bodies]) -> Shared {
    let (mut shared, mut pending) = (Shared::new(), Vec::new());
    'pieces: for piece in pieces {
        shared.add_unit(piece.unit());
        shared.add_scopes(piece.definitions());
        'functions: for it in piece.unit().functions() {
            pending.append(&mut asked_by(&it.item().get()));
        }
    }

    let mut generic = HashMap::new();
    'crates: for bodies in crates {
        'declarations: for it in bodies.declarations() {
            shared.add_declaration(&it.declaration);
        }
        'sources: for it in bodies.functions() {
            if let Some(source) = &it.source {
                generic.insert(it.id.to_bits(), &source.function);
            }
        }
    }

    while let Some(id) = pending.pop() {
        if let Some(function) = generic.remove(&id.to_bits()) {
            let mut asked = asked_by(&function.get());
            shared.add_all(&asked);
            pending.append(&mut asked);
        }
    }
    shared
}
