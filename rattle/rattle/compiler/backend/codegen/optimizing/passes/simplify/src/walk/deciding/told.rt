// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an instruction that assumes a number says of other registers.

ghost { from Rattle.simplify.specs.Walk.Reading use CeilingIs };
ghost { from Rattle.simplify.specs.Walk.Told use Readable as Readable_ };
ghost { from RattleLemmas.Options use IfSome };

use crate::walk::arith::parts_of;
use crate::walk::tables::values::{Values, def};
use machine::{Size, Width};
use mid::{Cond, Func, Inst, Operand, Reg, Test};
use mid_func::operand::{reg, same};
use support::word;

/// The register holds at most `most`.
#[derive(Drop)]
pub struct Ceiling {
    pub reg: Reg,
    pub most: u64,
}

/// Where `src` is the test `x < n` and holds 1, `x` is at most `n - 1`.
fn below_number(out: &Func, v: &Values, src: Reg) -> Option<Ceiling>
    requires { Readable_ out.now v.now × (src.id < out.now.nregs) }
    ensures { IfSome result (CeilingIs out.now v.now src 1) }
{
    let Inst::Set {
        test: Test::Int {
            cond: Cond::Ult,
            w: Width::W64,
            lhs: Operand::Reg { reg: x },
            rhs: Operand::Imm { bits },
        },
        ..
    } = def(out, v, reg(src))
    else {
        return None;
    };
    if bits == 0 {
        return None;
    }
    Some(Ceiling {
        reg: x,
        most: bits - 1,
    })
}

/// What `src` holding `bits` says of a register. Where `src` is the test `x >= y`, `x` reads as
/// `y + c` modulo the word, and the test holds, `y + c` does not wrap. Else it says only that `src`
/// is a word.
pub fn ceiling_of(out: &Func, v: &Values, src: Reg, bits: u64) -> Ceiling
    requires { Readable_ out.now v.now × (src.id < out.now.nregs) }
    ensures { CeilingIs out.now v.now src bits result }
{
    let any = Ceiling {
        reg: src,
        most: u64::MAX,
    };
    if bits != 1 {
        return any;
    }
    if let Some(below) = below_number(out, v, src) {
        return below;
    }
    let Inst::Set {
        test: Test::Int {
            cond: Cond::Uge,
            w: Width::W64,
            lhs,
            rhs: Operand::Reg { reg: low },
        },
        ..
    } = def(out, v, reg(src))
    else {
        return any;
    };
    let high = parts_of(out, v, Size::S64, lhs);
    let part = parts_of(out, v, Size::S64, reg(low));
    if !same(high.from, part.from) {
        return any;
    }
    Ceiling {
        reg: low,
        most: u64::MAX - word::sub(high.by, part.by),
    }
}
