// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A word that was put together from two numbers of 32 bits, and is taken apart again.

ghost { from Rattle.simplify.specs.Rules.Products use BothFit, HalvesOf, InReg };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_ };
ghost { from Rattle.simplify.specs.Walk.Values use InTable };

use crate::walk::tables::values::Values;
use crate::walk::words::products::{Pair, operands, shifted};
use ids::Label;
use machine::Width;
use mid::{BinOp, Func, Operand, REGS};

#[derive(Clone, Copy)]
pub struct Halves {
    pub low: Operand,
    pub high: Operand,
}

fn both_fit(v: &Values, low: Operand, high: Operand) -> Option<Halves>
    requires { InTable low × InTable high }
    ensures { BothFit v.now low high result }
{
    if v.known_of(low).fits(Width::W32) && v.known_of(high).fits(Width::W32) {
        Some(Halves { low, high })
    } else {
        None
    }
}

/// The two numbers of `low | high << 32`, in either order of the operands.
fn parts_of(out: &Func, v: &Values, word: Operand) -> Option<Halves>
    requires { Readable_ out.now v.now × Live out.now word }
    ensures { HalvesOf out.now v.now word result }
{
    let Pair::Of { x, y } = operands(out, v, BinOp::Or, word) else {
        return None;
    };
    if let Some(high) = shifted(out, v, BinOp::Shl, y) {
        return both_fit(v, x, high);
    }
    let high = shifted(out, v, BinOp::Shl, x)?;
    both_fit(v, y, high)
}

/// The two numbers of a word of the block `here`. A word from another block stays whole, since its
/// halves would take two registers all the way.
pub fn of(out: &Func, v: &Values, here: Label, word: Operand) -> Option<Halves>
    requires { Readable_ out.now v.now × Live out.now word }
    ensures { HalvesOf out.now v.now word result × InReg word result }
{
    let Operand::Reg { reg } = word else {
        return None;
    };
    if v.home[reg.id as usize % REGS].id != here.id {
        return None;
    }
    parts_of(out, v, word)
}
