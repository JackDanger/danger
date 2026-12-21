// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two shifts by numbers are one where they go the same way, as in a shift of 128 bits, whose upper
//! word lowering moves by 1 and then by the rest, and where the second takes back the first, as a
//! field that is packed and read again.

ghost { from Rattle.simplify.specs.Rules.Shifts use HasRoom, Joined as Joined_ };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_ };
ghost { from Rattle.walk_rules.specs.Lemmas.Arith use P };
ghost { from Rattle.walk_rules.specs.Lemmas.Bits use bits' as bits__ };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::tables::values::{Values, def};
use machine::Size;
use mid::{BinOp, Func, Inst, Operand};
use mid_func::operand::is_imm;
use support::word;

/// An operand, and the number that the operation takes with it.
#[derive(Clone, Copy)]
pub struct Shift {
    pub of: Operand,
    pub by: u64,
}

/// Whether `a` loses no bit in a left shift by `count`.
fn has_room(out: &Func, v: &Values, s: Size, a: Operand, count: u64) -> bool
    requires { Readable_ out.now v.now × Live out.now a × (count < bits__ s) }
    ensures { T result → HasRoom v.now s a count }
{
    let rest = word::bits(word::width_of(s)) as u64 - count;
    rest < 64 && v.known_of(a).hi < 1 << rest
}

/// What the operation may take in place of `a` and `count`.
pub fn joined(out: &Func, v: &Values, op: BinOp, s: Size, a: Operand, count: u64) -> Shift
    requires { Readable_ out.now v.now × Live out.now a × (count < P s) }
    ensures { Joined_ out.now v.now op s a count result }
{
    let alone = Shift { of: a, by: count };
    let Inst::Bin {
        op: first,
        s: size,
        lhs: of,
        rhs: Operand::Imm { bits },
        ..
    } = def(out, v, a)
    else {
        return alone;
    };
    let most = word::bits(word::width_of(s)) as u64;
    if size != s || is_imm(of) || bits >= most || count >= most {
        return alone;
    }
    let by = bits + count;
    match (first, op) {
        // A second shift of up to 3 stays, as the scale of an address.
        (BinOp::Shl, BinOp::Shl) if by < most && count > 3 => Shift { of, by },
        (BinOp::Shr, BinOp::Shr) if by < most => Shift { of, by },
        (BinOp::Shl, BinOp::Shr) if bits <= count && has_room(out, v, s, of, bits) => Shift {
            of,
            by: count - bits,
        },
        _ => alone,
    }
}
