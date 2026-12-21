// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The test for negative lanes, of a word that is known.

ghost { from Rattle.lanes_theory.specs.Lane use lane, per };
ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.simplify.specs.Walk.Told.Units use SignsKnown };
ghost { from Rattle.simplify.specs.Walk.Values use InTable };
ghost { from RattleLemmas.Lanes use ones_if };
ghost { from RattleLemmas.Words use sign_bit as msb };

use crate::walk::lanes::Line;
use crate::walk::tables::values::Values;
use machine::Width;
use mid::{Cond, LaneOp};

/// All ones in each lane whose top bit is set: the top bits, spread down over their lanes.
fn negatives(w: Width, word: u64) -> u64
    ensures {
        (i : ℕ) → i < per w → lane w result i ≡ ones_if (width w) (msb (width w) (lane w word i))
    }
{
    match w {
        Width::W8 => (word >> 7 & 0x0101_0101_0101_0101) * 0xFF,
        Width::W16 => (word >> 15 & 0x0001_0001_0001_0001) * 0xFFFF,
        Width::W32 => (word >> 31 & 0x0000_0001_0000_0001) * 0xFFFF_FFFF,
        Width::W64 => (word >> 63) * u64::MAX,
    }
}

pub fn known(v: &Values, line: Line) -> Option<u64>
    requires { InTable line.lhs × InTable line.rhs }
    ensures { SignsKnown v.now line result }
{
    let LaneOp::Test { cond: Cond::Sgt } = line.op else {
        return None;
    };
    let zero = v.known_of(line.lhs);
    let word = v.known_of(line.rhs);
    if zero.hi == 0 && word.lo == word.hi {
        Some(negatives(line.w, word.lo))
    } else {
        None
    }
}
