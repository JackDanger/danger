// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How many cells vector registers take, and which cells are worth one.

ghost { from Rattle.vector.specs.View use InTable };

use crate::turn::Turn;
use crate::hold::Cell;
use machine::Width;
use mid::{Func, Inst, Operand};

/// A budget for cells in vector registers. It is a price, and not a count of the machine's
/// registers.
pub const MOST_LANES: u32 = 32;

/// The words of a register of 32 bytes.
pub const REGISTER_WORDS: u32 = 4;

/// The larger budget for cells that are stored, each of which saves a load, a store and the wait
/// between them: the words of three quarters of the vector registers. The rest are for what a turn
/// loads and computes.
pub const MOST_STORED_LANES: u32 = 48;

/// What a general cell that is stored costs. Narrow neighbors may come to share a word.
pub fn stored_words(w: Width) -> u32 {
    match w {
        Width::W64 => 3,
        Width::W32 => 2,
        _ => 1,
    }
}

/// Whether a line on lanes makes what the cell takes, so that it shares a register with its
/// neighbors. A float alone takes a whole one, and is counted so past `MOST_LANES`.
pub fn takes_lanes(f: &Func, t: &Turn, c: Cell) -> bool
    requires { InTable f.now t.now }
{
    let Some(row) = c.store else {
        return false;
    };
    if row >= t.len() {
        return false;
    }
    let Inst::Store {
        src: Operand::Reg { reg: r },
        ..
    } = t.row(f, row)
    else {
        return false;
    };
    match t.writer(f, r) {
        Some(writer) => matches!(t.row(f, writer), Inst::Lanes { .. } | Inst::Block { .. }),
        None => false,
    }
}
