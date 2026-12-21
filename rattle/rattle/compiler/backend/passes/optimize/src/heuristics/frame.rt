// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Weighs a function's stack memory, which inlining it adds to each frame of its caller.

ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use HasItsTerms, terms_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use HasItsLocals };

use super::spare_types;
use crate::passes::finish::is_spared;
use crate::terms::Sizes;
use mir::{Function, Ty};

/// A struct of up to this many bytes is paid for by the statements that use it.
const FREE_BYTES: u64 = 64;

const BYTES_PER_STATEMENT: u64 = 8;

/// What counts of a variable or a storage of this size.
pub fn excess(bytes: u64) -> u64 {
    bytes.saturating_sub(FREE_BYTES)
}

/// In statements, for the sum of those.
pub fn frame_weight(excess: u64) -> Option<u32> {
    u32::try_from(excess / BYTES_PER_STATEMENT).ok()
}

/// Such storage and its spare variable share their room.
pub fn excess_of_spares(function: &Function<'_>, sizes: &mut Sizes<'_>) -> u64
    requires locals { HasItsLocals function.now }
    requires typed {
        HasItsTerms function.now × (length sizes.old.environment ≡ terms_of function.now)
    }
{
    let (parameters, variables) = (function.parameters.len(), function.variables.len());
    let wanted = spare_types(function.body.clone(), parameters, variables);
    let mut shared = 0u64;
    for &term in wanted.as_slice() {
        if let Some(bytes) = sizes.of(Ty::Term(term))
            && is_spared(bytes)
        {
            shared = shared.saturating_add(excess(bytes));
        }
    }
    shared
}
