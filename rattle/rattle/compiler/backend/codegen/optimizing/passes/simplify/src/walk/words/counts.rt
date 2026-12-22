// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A shift reads only the low bits of its count. So a mask that keeps all those bits does nothing,
//! also in a count `(x & mask) << by`, as in code that picks a field of a packed table.

ghost { from Rattle.simplify.specs.Walk.Reading use MaskedAlike, Recounted };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Both as Both_, Live, Readable as Readable_, Valued, WalkOk, out_of, word_of
};
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use On };
ghost { from Rattle.walk_rules.specs.Lemmas.Shifts use Shifts };

use crate::walk::arith::plain;
use crate::walk::arith::rotations::unmasked;
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::values::{Values, def};
use machine::Size;
use mid::{BinOp, Func, Inst, Operand};
use mid_func::operand::{imm, same};
use support::word;

/// A count moved up further keeps no bit of what a shift of 32 bits reads.
const MAX_RAISED: u64 = 5;

/// The count `from << by`, at 32 bits.
#[derive(Clone, Copy)]
pub struct Plain {
    pub from: Operand,
    pub by: u64,
}

/// What was masked to give `a`, if the mask keeps these bits, and else `a`.
fn under_mask(out: &Func, v: &Values, a: Operand, kept: u64) -> Operand
    requires { Readable_ out.now v.now × Live out.now a × (kept < 64) }
    ensures { MaskedAlike out.now v.now a kept result }
{
    match def(out, v, a) {
        Inst::Bin {
            op: BinOp::And,
            lhs,
            rhs: Operand::Imm { bits },
            ..
        } if bits & kept == kept => lhs,
        _ => a,
    }
}

/// A count with the same low bits and no mask. It waits for the last walk, since `known::bin` reads
/// the bound that the masks set on the count.
fn raised(w: &Walk, s: Size, count: Operand) -> Option<Plain>
    requires { WalkOk w.now × Live (out_of w.now) count }
    ensures { Recounted w.now s count result }
{
    if w.stage == Stage::Early {
        return None;
    }
    let Inst::Bin {
        op: BinOp::Shl,
        lhs,
        rhs: Operand::Imm { bits: by },
        ..
    } = def(w.out, &w.t.values, count)
    else {
        return None;
    };
    if by > MAX_RAISED {
        return None;
    }
    let read = word::bits(word::width_of(s)) as u64 - 1;
    let once = under_mask(w.out, &w.t.values, lhs, read >> by);
    if same(once, lhs) {
        return None;
    }
    // The first mask may stand on a second, as a byte's cast does.
    let from = under_mask(w.out, &w.t.values, once, read >> by);
    Some(Plain { from, by })
}

/// A shift by a register, whose count sheds such masks in the last walk.
pub fn shifted(w: &mut Walk, dest: Dest, op: BinOp, s: Size, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) a
        × Live (out_of w.old) b
        × Shifts op
    }
    ensures { Valued w.old w.new dest (Both_ a b) (word_of (On s op a b)) result }
{
    if let Some(found) = raised(w, s, b) {
        let by = imm(found.by);
        let count = plain(w, Dest::Fresh, BinOp::Shl, Size::S32, found.from, by);
        return plain(w, dest, op, s, a, count);
    }
    if w.stage == Stage::Early {
        return plain(w, dest, op, s, a, b);
    }
    let count = unmasked(w.out, &w.t.values, s, b);
    plain(w, dest, op, s, a, count)
}
