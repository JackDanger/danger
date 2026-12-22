// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two sums of bytes that are added. Where no byte of the total can pass 255, the bytes add first
//! and are summed once, as with counts of bits from a table.

ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use BinOp, LaneOp };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost {
  from Rattle.simplify.specs.Walk.Told.Summed use
    BitsOf, Joined as Joined_, Looked, Most as Most_, SumOf, Summing
};
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::lanes::choosing::masks::{defined, is_word};
use crate::walk::lanes::widths::tallies::{base_of, on_base};
use crate::walk::lanes::{Line, beside, sides};
use crate::walk::state::{Stage, Walk};
use machine::Width;
use mid::{BinOp, LaneOp, Operand, Reg, VectorOp};
use mid_func::lanes;
use shallow::Descent;

const ADD: LaneOp = LaneOp::Each { op: BinOp::Add };

const SUM: LaneOp = LaneOp::Vector {
    op: VectorOp::SumAbs,
};

const MAX_BYTE: u64 = 255;

/// How many sums down the bytes are followed.
const MAX_DEPTH: u32 = 8;

const ROOM: usize = MAX_DEPTH as usize + 1;

/// The bits that any byte of the word has.
fn bits_in(word: u64) -> u64
    ensures { BitsOf word result }
{
    let halves = word | word >> 32;
    let quarters = halves | halves >> 16;
    (quarters | quarters >> 8) & MAX_BYTE
}

/// The bits that a byte of the word may have, if a look-up in a known table wrote it.
fn looked_up(w: &Walk, a: Operand) -> u64
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { Looked w.now a result }
{
    let Some(line) = defined(w, a) else {
        return MAX_BYTE;
    };
    let LaneOp::Lookup { .. } = line.op else {
        return MAX_BYTE;
    };
    let table = w.t.values.known_of(line.lhs);
    if table.is_exact() {
        bits_in(table.lo)
    } else {
        MAX_BYTE
    }
}

/// A number that no byte of the word passes, by one look-up or an `Or` of two.
fn most_looked_up(w: &Walk, a: Operand) -> u64
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { Most_ w.now a result }
{
    match defined(w, a) {
        Some(line) if lanes::same(line.op, LaneOp::Each { op: BinOp::Or }) => {
            looked_up(w, line.lhs) | looked_up(w, line.rhs)
        }
        _ => looked_up(w, a),
    }
}

/// A number that no byte of the word passes.
fn most(w: &Walk, a: Operand) -> u64
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { Most_ w.now a result }
{
    let mut total = 0;
    let mut terms = Descent::<_, ROOM>::new(a, MAX_DEPTH);
    while let Some((term, depth)) = terms.next() {
        match defined(w, term) {
            Some(line) if depth > 0 && lanes::same(line.op, ADD) && line.w == Width::W8 => {
                terms.enter_both(line.lhs, line.rhs);
            }
            _ => total = (total + most_looked_up(w, term)).min(MAX_BYTE),
        }
    }
    total
}

/// The sum of the bytes of `x` and of `y`, and what it is added onto, if anything.
#[derive(Clone, Copy)]
struct Sum {
    onto: Option<Operand>,
    x: Operand,
    y: Operand,
    zero: Operand,
}

/// The line that sums the bytes of its first operand, as their distances from 0.
fn summing(w: &Walk, a: Operand) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { Summing w.now a result }
{
    let line = defined(w, a)?;
    if lanes::same(line.op, SUM) && is_word(w, line.rhs, 0) {
        Some(line)
    } else {
        None
    }
}

fn adds_words(line: Line) -> bool
    ensures { T result → (line.op ≡ LaneOp.Each BinOp.Add) × (line.w ≡ Width.W64) }
{
    lanes::same(line.op, ADD) && line.w == Width::W64
}

/// The sum that the line adds up, as `x + y` or as `(onto + x) + y`.
fn find(w: &Walk, line: Line) -> Option<Sum>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SumOf w.now line result }
{
    if !adds_words(line) {
        return None;
    }
    let last = summing(w, line.rhs)?;
    let (y, zero) = (last.lhs, last.rhs);
    if let Some(first) = summing(w, line.lhs) {
        let (onto, x) = (None, first.lhs);
        return Some(Sum { onto, x, y, zero });
    }
    let inner = defined(w, line.lhs)?;
    if !adds_words(inner) {
        return None;
    }
    let (onto, x) = (Some(inner.lhs), summing(w, inner.rhs)?.lhs);
    Some(Sum { onto, x, y, zero })
}

/// The sum of the line paired with this one, if any, and else `own`. It only fills the other half
/// of the register, so a wrong one costs nothing.
fn mate_of(w: &Walk, dst: Reg, own: Sum) -> Sum
    requires { WalkOk w.now }
{
    let Some(other) = beside::mate(w, dst) else {
        return own;
    };
    match find(w, other) {
        Some(found) => found,
        None => own,
    }
}

/// The value of a line that adds two such sums, if the bytes' sums fit a byte.
pub fn joined(w: &mut Walk, dst: Reg, line: Line) -> Option<Operand>
    requires { WalkOk w.old × Live (out_of w.old) line.lhs × Live (out_of w.old) line.rhs }
    ensures { Joined_ w.old w.new dst line result }
{
    if w.stage != Stage::Last || !lanes::has(&w.t.lanes, ADD, Width::W8) {
        return None;
    }
    let own = find(w, line)?;
    if most(w, own.x) + most(w, own.y) > MAX_BYTE {
        return None;
    }
    let mate = mate_of(w, dst, own);
    let xs = sides::with_mate(w, own.x, mate.x);
    let ys = sides::with_mate(w, own.y, mate.y);
    let zeros = sides::with_mate(w, own.zero, mate.zero);
    let base = base_of(w, own.onto, mate.onto);
    let bytes = sides::step(w, ADD, Width::W8, xs, ys);
    let sum = sides::step(w, SUM, Width::W8, bytes, zeros);
    Some(on_base(w, Width::W64, base, sum).own)
}
