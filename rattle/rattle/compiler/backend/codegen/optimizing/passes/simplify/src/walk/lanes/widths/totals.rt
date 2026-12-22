// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The sum of the lanes of a vector of bytes that was widened, as sums of distances.

ghost { from Rattle.simplify.specs.Walk.Reading use lanes_word };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Both as Both_, Holding, Live, Valued, WalkOk, out_of
};
ghost {
  from Rattle.simplify.specs.Walk.Told.Totals use
    Apart as Apart_, Before, BytesTotal, ChosenBy, Listed, MovedFrom, SumOf, Unfolded, Words,
    add_line, low_word, no_operand, total_word, words_word
};
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from native.List use get_or };

use crate::walk::arith;
use crate::walk::lanes::choosing::masks::defined;
use crate::walk::lanes::widths::packs::unzipped;
use crate::walk::lanes::{Line, moved, numbered};
use crate::walk::state::{Dest, Walk};
use crate::walk::tables::value_table::Key;
use crate::walk::tables::values::def;
use ids::Class;
use machine::Width;
use mid::{BinOp, Cond, Inst, LaneOp, Operand, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, reg, same, same_pair};

const ADD: LaneOp = LaneOp::Each { op: BinOp::Add };

const SUM_ABS: LaneOp = LaneOp::Vector {
    op: VectorOp::SumAbs,
};

/// A vector has no more words of bytes.
const WORDS: usize = 8;

#[derive(Drop)]
struct Bytes {
    words: [Operand; WORDS],
    len: usize,
}

fn sum_of(w: &Walk, a: Operand) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { SumOf w.now a result }
{
    let line = defined(w, a)?;
    if lanes::same(line.op, ADD) && line.w == Width::W16 {
        Some(line)
    } else {
        None
    }
}

/// The word to which its own lanes from bit `by` on were added.
fn unfolded(w: &Walk, a: Operand, by: u64) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { Unfolded w.now a by result }
{
    let sum = sum_of(w, a)?;
    let upper = defined(w, sum.rhs)?;
    let shr = LaneOp::Vector { op: VectorOp::Shr };
    let is_shift = lanes::same(upper.op, shr) && upper.w == Width::W64;
    if is_shift && same(upper.lhs, sum.lhs) && same(upper.rhs, imm(by)) {
        Some(sum.lhs)
    } else {
        None
    }
}

/// Lists, from the last, the words of bytes whose low lanes `low` sums and whose high lanes `high`.
fn list(w: &Walk, low: Operand, high: Operand, found: &mut Bytes) -> bool
    requires {
        WalkOk w.now
        × Live (out_of w.now) low
        × Live (out_of w.now) high
        × (found.old.len ≡ 0)
        × (length found.old.words ≡ 8)
    }
    ensures { T result → Listed w.now low high found.new }
{
    let mut a = low;
    let mut b = high;
    while found.len < WORDS {
        if let Some(word) = unzipped(w, Width::W8, a, b) {
            found.words[found.len] = word;
            found.len += 1;
            return true;
        }
        let (Some(x), Some(y)) = (sum_of(w, a), sum_of(w, b)) else {
            return false;
        };
        let Some(word) = unzipped(w, Width::W8, x.rhs, y.rhs) else {
            return false;
        };
        found.words[found.len] = word;
        found.len += 1;
        a = x.lhs;
        b = y.lhs;
    }
    false
}

fn chosen(w: &Walk, cond: Cond, a: Operand) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { ChosenBy w.now cond a result }
{
    let line = defined(w, a)?;
    if lanes::same(line.op, LaneOp::Choose { cond }) && line.w == Width::W8 {
        Some(line)
    } else {
        None
    }
}

/// The two words between whose bytes this word holds the distances.
fn apart(w: &Walk, a: Operand) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { Apart_ w.now a result }
{
    let gap = defined(w, a)?;
    let most = chosen(w, Cond::Ugt, gap.lhs)?;
    let least = chosen(w, Cond::Ult, gap.rhs)?;
    let is_gap = lanes::same(gap.op, LaneOp::Each { op: BinOp::Sub }) && gap.w == Width::W8;
    if is_gap && same_pair(most.lhs, most.rhs, least.lhs, least.rhs) {
        Some(least)
    } else {
        None
    }
}

fn total_of(w: &mut Walk, a: Operand, zero: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) a × Live (out_of w.old) zero }
    ensures { Valued w.old w.new Dest.Fresh (Both_ a zero) (total_word a zero) result }
{
    let (lhs, rhs) = match apart(w, a) {
        Some(two) => (two.lhs, two.rhs),
        None => (a, zero),
    };
    let line = Line {
        op: SUM_ABS,
        w: Width::W8,
        lhs,
        rhs,
    };
    numbered(w, Dest::Fresh, line)
}

fn added(w: &mut Walk, lhs: Operand, rhs: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) lhs × Live (out_of w.old) rhs }
    ensures { Valued w.old w.new Dest.Fresh (Both_ lhs rhs) (lanes_word (add_line lhs rhs)) result }
{
    let line = Line {
        op: ADD,
        w: Width::W64,
        lhs,
        rhs,
    };
    numbered(w, Dest::Fresh, line)
}

/// Adds the upper half of the words to the lower half, so that neighbors stay side by side.
fn summed(w: &mut Walk, found: &Bytes) -> Operand
    requires {
        WalkOk w.old
        × (0 < found.now.len)
        × (found.now.len ≤ 8)
        × (length found.now.words ≡ 8)
        × ((k : ℕ) → k < found.now.len → Live (out_of w.old) (get_or found.now.words k no_operand))
    }
    ensures {
        Live (out_of w.new) result
        × Before w.old w.new
            (Words found.now)
            (Holding result)
            (words_word found.now)
            (low_word result)
    }
{
    let zero = reg(moved(w, Dest::Fresh, imm(0)));
    let mut totals = [zero; WORDS];
    for k in 0..found.len {
        totals[k] = total_of(w, found.words[found.len - 1 - k], zero);
    }
    let mut len = found.len;
    while len > 1 {
        let half = (len + 1) / 2;
        for k in 0..len - half {
            totals[k] = added(w, totals[k], totals[half + k]);
        }
        len = half;
    }
    totals[0]
}

/// The vector register that a move brought the word from, if the table says so: a move may read
/// a phi's register, which is written again.
pub fn moved_from(w: &Walk, a: Operand) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { MovedFrom w.now a result }
{
    let Inst::Move { src, .. } = def(w.out, &w.t.values, a) else {
        return None;
    };
    let Operand::Reg { .. } = src else {
        return None;
    };
    let class = Class::Int;
    let key = Key::Moved { class, src };
    match w.t.table.find(&w.analyses.dom, &key, w.block) {
        Some(found) if same(found, a) => Some(src),
        _ => None,
    }
}

/// The low 16 bits of `a`, if it is such a sum, moved from a vector register.
pub fn of_bytes(w: &mut Walk, dest: Dest, a: Operand) -> Option<Operand>
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a }
    ensures { BytesTotal w.old w.new dest a result }
{
    let src = moved_from(w, a)?;
    if !lanes::has(&w.t.lanes, SUM_ABS, Width::W8) {
        return None;
    }
    let halves = unfolded(w, src, 16)?;
    let lanes = unfolded(w, halves, 32)?;
    let sides = sum_of(w, lanes)?;
    let mut found = Bytes {
        words: [src; WORDS],
        len: 0,
    };
    if !list(w, sides.lhs, sides.rhs, &mut found) {
        return None;
    }
    let total = summed(w, &found);
    let k = w.t.values.known_of(total);
    let dst = w.target(Dest::Fresh);
    let word = w.define(Inst::Move { dst, src: total }, dst, k);
    Some(arith::zext(w, dest, Width::W16, word))
}
