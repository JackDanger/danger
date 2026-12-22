// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the blocks before a head hand to its phi registers.

ghost { from Rattle.simplify.specs.Kept use Good };

use crate::unroll::counted::Tables;
use crate::unroll::measure::def;
use mid::{Func, Inst, Operand, Reg};

/// The number that the operand is, or that a move gives it.
pub fn number_in(f: &Func, t: &Tables, a: Operand) -> Option<u64>
    requires { Good f.now }
{
    match a {
        Operand::Imm { bits } => Some(bits),
        Operand::Reg { reg } => match def(f, t, reg) {
            Inst::Move {
                src: Operand::Imm { bits },
                ..
            } => Some(bits),
            _ => None,
        },
    }
}
