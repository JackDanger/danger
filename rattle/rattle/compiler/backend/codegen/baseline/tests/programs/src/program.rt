// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generated program, and its items' ids.

use base::ItemId;
use mir::{PackedDeclaration, PackedFunction};

#[derive(Drop)]
pub struct Program {
    pub functions: Vec<(ItemId, PackedFunction)>,
    pub declarations: Vec<(ItemId, PackedDeclaration)>,
}

/// The items that every program has.
#[derive(Clone, Copy)]
pub enum Fixed {
    Main = 1,
    Print,
    Identity,
    Worker,
    Sample,
    Never,
    Counter,
    LocalCounter,
    Value,
    Links,
    Vectors,
    Pair,
    /// Runs out of stack.
    Overflow,
    /// Just aborts. The interpreter runs it in place of `Overflow`, which would fill its memory.
    Abort,
    /// A static that is never written, though the optimizer can't tell.
    Zero,
    Checksum,
}

impl Fixed {
    pub fn id(self) -> ItemId {
        id(0, self as u32)
    }
}

pub fn type_id(index: u32) -> ItemId {
    id(1, index)
}

pub fn impl_id(index: u32) -> ItemId {
    id(2, index)
}

pub fn method_id(impl_index: u32, method: u32) -> ItemId {
    id(3, 10 * impl_index + method)
}

pub fn function_id(index: u32) -> ItemId {
    id(4, index)
}

/// The ids that follow a function's are left for its scopes.
fn id(kind: u32, index: u32) -> ItemId {
    ItemId::from_bits((1000 * kind as u64 + index as u64) << 10)
}
