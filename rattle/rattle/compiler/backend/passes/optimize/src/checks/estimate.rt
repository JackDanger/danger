// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Guesses how much stack a function's code will take, so that a large one can be optimized less.
//!
//! Nothing rests on it.

use limits::{MAX_FIXED_STORAGE_BYTES, MAX_FIXED_VALUE_BYTES};
use mir::{FunctionRef, List, Operand, Rvalue, Statement};

/// A thunk's words, the return address, the saved registers and the frame's padding.
const FRAME_BYTES: u64 = 48 + 16 + 16 + 16;

/// A thunk's copy, and two words on the stack.
const PARAMETER_BYTES: u64 = 40 + 16;

const WORD: u64 = 8;

const PAIR: u64 = 16;

/// The longest vector that a register holds.
const VECTOR_BYTES: u64 = 32;

/// Small values live in registers, and share about this much room when they can't.
const SPILL_BYTES: u64 = 256;

/// What a body adds to the fixed part of the frame, and how far it goes below that.
#[derive(Clone, Copy)]
pub struct Depth {
    fixed: u64,
    below: u64,
}

impl Depth {
    pub const NOTHING: Depth = Depth { fixed: 0, below: 0 };

    /// What a statement needs together with the storages around it, which need this. `storage` is the
    /// size of its own.
    #[inline]
    pub fn with(self, statement: &Statement<'_>, storage: u64) -> Depth {
        let own = own_depth(statement, storage);
        Depth {
            fixed: self.fixed.saturating_add(own.fixed),
            below: self.below.saturating_add(own.below),
        }
    }

    pub fn max(self, other: Depth) -> Depth {
        Depth {
            fixed: self.fixed.max(other.fixed),
            below: self.below.max(other.below),
        }
    }
}

/// The room of some locals.
#[derive(Clone, Copy)]
pub struct Homes {
    large: u64,
    small: u64,
}

impl Homes {
    pub const NONE: Homes = Homes { large: 0, small: 0 };

    pub fn add(&mut self, bytes: u64, is_vector: bool) {
        let size = in_words(bytes);
        let extra = if size > MAX_FIXED_VALUE_BYTES {
            WORD + PAIR
        } else {
            0
        };
        if size <= PAIR || (is_vector && size <= VECTOR_BYTES) {
            self.small = self.small.saturating_add(size);
        } else {
            self.large = self.large.saturating_add(size).saturating_add(extra);
        }
    }

    /// With no room shared.
    pub fn all_bytes(self) -> u64 {
        self.large.saturating_add(self.small)
    }

    fn bytes(self) -> u64 {
        self.large.saturating_add(self.small.min(SPILL_BYTES))
    }
}

/// An estimate for O3's code, to compare with the function's limit. `body` is the deepest statement's.
pub fn frame_estimate(count: usize, parameters: Homes, variables: Homes, body: Depth) -> u64 {
    let passing = PARAMETER_BYTES.saturating_mul(count as u64);
    let locals = parameters.bytes().saturating_add(variables.bytes());
    let entry = FRAME_BYTES.saturating_add(passing);
    let inside = body.fixed.saturating_add(body.below);
    entry.saturating_add(locals).saturating_add(inside)
}

fn in_words(bytes: u64) -> u64 {
    bytes.saturating_add(WORD - 1) / WORD * WORD
}

#[inline]
fn own_depth(statement: &Statement<'_>, storage: u64) -> Depth {
    match statement {
        Statement::Assign(_, Rvalue::FunctionPointer(name)) => call_depth(name, List::empty()),
        Statement::Call(_, name, arguments) => call_depth(name, arguments.clone()),
        Statement::WithStorage(..) => {
            let size = in_words(storage);
            let own = if size > MAX_FIXED_STORAGE_BYTES {
                0
            } else {
                size
            };
            Depth {
                fixed: own.saturating_add(PAIR),
                below: PAIR,
            }
        }
        Statement::Cond(..) | Statement::Switch(..) | Statement::Block(_) | Statement::Loop(_) => {
            Depth::NOTHING
        }
        _ => Depth {
            fixed: PAIR,
            below: 0,
        },
    }
}

fn call_depth(name: &FunctionRef<'_>, arguments: List<'_, Operand>) -> Depth {
    let tables = match name {
        FunctionRef::Function(_, generic) | FunctionRef::Method(_, _, _, generic) => generic.len(),
        _ => 0,
    };
    let below = PAIR.saturating_mul(arguments.len() as u64);

    let mut fixed = PAIR.saturating_add(WORD.saturating_mul(tables as u64));
    for argument in arguments {
        if !matches!(argument, Operand::Copy(_)) {
            fixed = fixed.saturating_add(2 * PAIR);
        }
    }
    Depth { fixed, below }
}
