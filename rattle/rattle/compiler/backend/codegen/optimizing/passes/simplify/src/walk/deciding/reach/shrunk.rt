// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a signed division by a number, or a shift that keeps the sign, leaves of a reach.

ghost { from Rattle.simplify.specs.Rules.Gaps use AskedIn };
ghost { from Rattle.simplify.specs.Rules.Reach use Divides, Lies, Raises, Shrinks, shrunk };
ghost { from Rattle.simplify.specs.Walk.Told use Live };
ghost { from RattleLemmas.Options use IfSome };

use crate::walk::deciding::gaps::Question;
use crate::walk::deciding::reach::{Reach, most, whole};
use crate::walk::tables::value_table::Key;
use crate::walk::tables::values::def;
use machine::{Size, Width};
use mid::{BinOp, DivOp, Inst, Operand};
use mid_func::operand::{imm, reg, same};
use support::word;

/// The word lies `by` times nearer to 0 than `of`.
#[derive(Clone, Copy)]
pub struct Shrunk {
    pub s: Size,
    pub of: Operand,
    pub by: u64,
}

/// The greatest divisor that is looked at.
const MAX_BY: u64 = 1 << 30;

/// The division that gave `x`, as the table of values has it.
fn division(q: &Question, x: Operand, op: DivOp) -> Option<Shrunk>
    requires { AskedIn q.now × Live q.now.out.now x }
    ensures { IfSome result (Divides q.now x op) }
{
    let Inst::Div {
        s,
        lhs: Operand::Reg { reg: whole },
        rhs: Operand::Imm { bits: by },
        ..
    } = def(q.out, &q.t.values, x)
    else {
        return None;
    };
    if by == 0 || by > MAX_BY {
        return None;
    }
    let (lhs, rhs) = (reg(whole), imm(by));
    let found = q
        .t
        .table
        .find(q.dom, &Key::Divided { op, s, lhs, rhs }, q.at)?;
    if !same(found, x) {
        return None;
    }
    Some(Shrunk { s, of: lhs, by })
}

pub fn shrunk(q: &Question, x: Operand) -> Option<Shrunk>
    requires { AskedIn q.now × Live q.now.out.now x }
    ensures { IfSome result (Shrinks q.now x) }
{
    if let Inst::Bin {
        op: BinOp::Sar,
        s,
        lhs: of,
        rhs: Operand::Imm { bits },
        ..
    } = def(q.out, &q.t.values, x)
    {
        if bits > 30 {
            return None;
        }
        let by = 1 << bits;
        return Some(Shrunk { s, of, by });
    }
    division(q, x, DivOp::SignedDiv)
}

/// The other way: a shift to the left is a product.
pub fn raised(q: &Question, x: Operand) -> Option<Shrunk>
    requires { AskedIn q.now × Live q.now.out.now x }
    ensures { IfSome result (Raises q.now x) }
{
    let Inst::Bin {
        op: BinOp::Shl,
        s,
        lhs: of,
        rhs: Operand::Imm { bits },
        ..
    } = def(q.out, &q.t.values, x)
    else {
        return None;
    };
    if bits > 30 {
        return None;
    }
    let by = 1 << bits;
    Some(Shrunk { s, of, by })
}

/// A shift rounds down, so the part below 0 is rounded up.
pub fn divided(found: Reach, by: u64) -> Reach
    requires { (0 < by) × (by ≤ 1073741824) × (found.below ≤ 9223372036854775808) }
    ensures { result ≡ shrunk found by }
{
    Reach {
        below: (found.below + (by - 1)) / by,
        above: found.above / by,
    }
}

/// A remainder is nearer to 0 than its divisor.
pub fn by_rest(q: &Question, w: Width, x: Operand) -> Reach
    requires { AskedIn q.now × Live q.now.out.now x }
    ensures { Lies q.now w x result }
{
    let Some(rest) = division(q, x, DivOp::SignedRem) else {
        return whole(w);
    };
    if word::bits(w) > word::bits(word::width_of(rest.s)) || rest.by > most(w) {
        return whole(w);
    }
    Reach {
        below: rest.by - 1,
        above: rest.by - 1,
    }
}
