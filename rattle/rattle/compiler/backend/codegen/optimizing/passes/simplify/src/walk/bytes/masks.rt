// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A word whose bits are tests of neighboring bytes, one bit for each, is the top bits of those
//! tests on lanes. `gather` proposes the lines, and `links` checks that each bit is the same.

mod gather;
mod links;
pub(super) mod places;
mod traced;

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.types use Inst };
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest, Selecting };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Both as Both_, Holding, Live, Valued, WalkOk, inst_word, operand_word, out_of, word_of
};
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use On };

use crate::blocks::row_in;
use crate::walk::arith;
use crate::walk::bytes::fields;
use crate::walk::deciding::picked;
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::values::{class, def};
use ids::{Class, Label};
use machine::Size;
use mid::{BLOCKS, BinOp, Func, Inst, Operand, Reg, Term, Test};
use mid_func::operand::{imm, same};

/// Fewer tests take no more lines one by one.
const FEWEST: u32 = 8;

/// The top bits of eight words of bytes.
const MOST: u32 = 64;

/// Whether a mask of this many bits is made of whole loads.
pub fn is_count(count: u32) -> bool {
    count >= FEWEST && count <= MOST && count % 4 == 0
}

/// How many lines after a bit's own are searched for the next bit.
const MAX_ROWS: u32 = 24;

/// Whether the line shifts by `nth`, or sets that bit, if it is past those of a flag's first moves.
fn makes_bit(inst: Inst, nth: u32) -> bool
    requires { nth < 64 }
{
    match inst {
        Inst::Bin {
            op: BinOp::Shl,
            rhs,
            ..
        } => same(rhs, imm(nth as u64)),
        Inst::Bin {
            op: BinOp::Or,
            rhs,
            ..
        } => nth > 1 && same(rhs, imm(1 << nth)),
        _ => false,
    }
}

/// The row after the one of the block that writes `dst`, counted from the block's first.
fn row_after(f: &Func, block: Label, dst: Reg) -> u32
    requires { Sized f.now }
{
    let rows = f.blocks[block.id as usize % BLOCKS].insts;
    for k in 0..rows.len {
        match row_in(f, rows, k) {
            Inst::Bin { dst: to, .. } | Inst::Select { dst: to, .. } if to.id == dst.id => {
                return k + 1;
            }
            _ => {}
        }
    }
    rows.len
}

/// Whether a line soon after the writer of `dst` makes bit `next`, so that the mask goes on. The
/// turns of an unrolled loop may still be blocks of their own.
fn goes_on(f: &Func, block: Label, dst: Reg, next: u32) -> bool
    requires { Sized f.now × (next < 64) }
{
    let mut at = f.blocks[block.id as usize % BLOCKS];
    let mut k = row_after(f, block, dst);
    for counter in 0..MAX_ROWS {
        if k < at.insts.len {
            if makes_bit(row_in(f, at.insts, k), next) {
                return true;
            }
            k += 1;
        } else if let Term::Jump { to } = at.term {
            at = f.blocks[to.id as usize % BLOCKS];
            k = 0;
        } else {
            return false;
        }
    }
    false
}

/// The place to which a shift moved a flag.
fn flag_place(w: &Walk, word: Operand) -> Option<u32>
    requires { WalkOk w.now × Live (out_of w.now) word }
{
    let Inst::Bin {
        op: BinOp::Shl,
        lhs,
        rhs: Operand::Imm { bits },
        ..
    } = def(w.out, &w.t.values, word)
    else {
        return None;
    };
    if bits < MOST as u64 && w.t.values.known_of(lhs).hi == 1 {
        Some(bits as u32)
    } else {
        None
    }
}

/// The place of the one bit that an or set.
fn added_place(w: &Walk, with: Operand) -> Option<u32>
    requires { WalkOk w.now × Live (out_of w.now) with }
{
    let Inst::Bin {
        op: BinOp::Or,
        rhs: Operand::Imm { bits },
        ..
    } = def(w.out, &w.t.values, with)
    else {
        return None;
    };
    if bits.count_ones() == 1 {
        Some(bits.trailing_zeros())
    } else {
        None
    }
}

/// How many bits the mask has, if the line that writes `dst` sets its last one at `place`. Else 0.
fn count_at(w: &Walk, dst: Reg, place: Option<u32>) -> u32
    requires { WalkOk w.now }
    ensures { result ≤ 64 }
{
    match place {
        Some(last) if last < MOST => count_unless(w, dst, last + 1, (last + 1) % MOST),
        _ => 0,
    }
}

/// The count, unless it is none for a mask or a line that makes bit `next` follows.
fn count_unless(w: &Walk, dst: Reg, count: u32, next: u32) -> u32
    requires { WalkOk w.now × (next < 64) }
    ensures { result ≤ 64 }
{
    if count == MOST {
        return MOST;
    }
    if count < MOST && is_count(count) && !goes_on(w.f, w.block, dst, next) {
        count
    } else {
        0
    }
}

/// How many bits the mask has, if it was moved up by one to take `flag` as its last. Else 0.
fn pushed_count(w: &Walk, dst: Reg, moved: Operand, flag: Operand) -> u32
    requires { WalkOk w.now × Live (out_of w.now) moved × Live (out_of w.now) flag }
    ensures { result ≤ 64 }
{
    let Inst::Bin {
        op: BinOp::Shl,
        lhs,
        rhs,
        ..
    } = def(w.out, &w.t.values, moved)
    else {
        return 0;
    };
    if !same(rhs, imm(1)) || w.t.values.known_of(flag).hi != 1 {
        return 0;
    }
    let unused = w.t.values.known_of(lhs).hi.leading_zeros();
    count_unless(w, dst, (MOST + 1).saturating_sub(unused), 1)
}

/// How many bits the mask has that the line completes, or 0.
fn count_of(w: &Walk, dst: Reg, a: Operand, b: Operand) -> u32
    requires { WalkOk w.now × Live (out_of w.now) a × Live (out_of w.now) b }
    ensures { result ≤ 64 }
{
    let place = match flag_place(w, b) {
        None => flag_place(w, a),
        found => found,
    };
    let placed = count_at(w, dst, place);
    if placed > 0 {
        return placed;
    }
    let pushed = pushed_count(w, dst, a, b);
    if pushed > 0 {
        pushed
    } else {
        pushed_count(w, dst, b, a)
    }
}

/// The mask from lanes, or the word as it stands.
fn from_lanes(w: &mut Walk, word: Operand, count: u32) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) word × (count ≤ 64) }
    ensures { Valued w.old w.new Dest.Fresh (Holding word) (operand_word word) result }
{
    let flipped = gather::is_flipped(w, word);
    let Some(found) = gather::mask(w, word, count, flipped) else {
        return word;
    };
    if links::agree(w, word, found, count, flipped) {
        found
    } else {
        word
    }
}

/// Only the last walk asks, since the steps on loops take no line on lanes.
pub fn bin(w: &mut Walk, dst: Reg, op: BinOp, s: Size, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) (Dest.Reg dst)
        × Live (out_of w.old) a
        × Live (out_of w.old) b
    }
    ensures { Valued w.old w.new (Dest.Reg dst) (Both_ a b) (word_of (On s op a b)) result }
{
    if w.stage != Stage::Last || (op != BinOp::Or && op != BinOp::Add) {
        return fields::bin(w, dst, op, s, a, b);
    }
    let count = count_of(w, dst, a, b);
    if count == 0 {
        return fields::bin(w, dst, op, s, a, b);
    }
    let word = arith::bin(w, Dest::Fresh, op, s, a, b);
    from_lanes(w, word, count)
}

pub fn select(w: &mut Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures {
        Valued w.old w.new
          (Dest.Reg dst)
          (Selecting test yes no)
          (inst_word (Inst.Select test dst yes no))
          result
    }
{
    if w.stage != Stage::Last || class(w.out, dst) != Class::Int {
        return picked::select(w, dst, test, yes, no);
    }
    let place = match added_place(w, yes) {
        None => added_place(w, no),
        found => found,
    };
    let count = count_at(w, dst, place);
    if count == 0 {
        return picked::select(w, dst, test, yes, no);
    }
    let word = picked::choose(w, test, yes, no);
    from_lanes(w, word, count)
}
