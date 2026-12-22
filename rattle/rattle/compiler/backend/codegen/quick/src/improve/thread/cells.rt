// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is known on a way.

use flat_ir::{Value, Variable};

/// The low bytes of a word.
#[derive(Clone, Copy)]
pub struct Known {
    pub bytes: u8,
    pub bits: u64,
}

pub const UNKNOWN: Known = Known { bytes: 0, bits: 0 };

/// A value of the old program, and the new one that is the same.
#[derive(Clone, Copy)]
pub struct Cell {
    pub old: Value,
    pub new: Value,
    pub known: Known,
}

#[derive(Clone, Copy)]
pub struct Held {
    pub variable: Variable,
    pub known: Known,
}
