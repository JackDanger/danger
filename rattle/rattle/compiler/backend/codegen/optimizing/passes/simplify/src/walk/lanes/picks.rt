// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A lane that leaves its word, through memory or a general register, to be spread over the lanes:
//! the word's register has it.

ghost { from Rattle.lanes_theory.specs.Lemmas.Lookups.Picking use of_four };
ghost { from Rattle.mid.types use LaneOp, Operand };
ghost { from Rattle.simplify.specs.Rules.Flagging use Spreads };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Told.Clamps use Undone };
ghost { from Rattle.simplify.specs.Walk.Told.Places use AfterLower, PickedFrom, PlaceOf };
ghost {
  from Rattle.simplify.specs.Walk.Told.Units use
    Moved as Moved_, PicksKnown, SameIf, SpreadsIf, WordIs
};
ghost { from Rattle.simplify.specs.Walk.Values use InTable };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::deciding::conditions::unextended;
use crate::walk::lanes::choosing::masks::defined;
use crate::walk::lanes::floats::relaned::cleared;
use crate::walk::lanes::{Line, beside, numbered};
use crate::walk::memory::address::{Step, offset_addr};
use crate::walk::state::{Dest, Walk};
use crate::walk::tables::value_table::Key;
use crate::walk::tables::values::{Values, class, def};
use ids::Class;
use machine::{Size, Width};
use mid::{Addr, BinOp, Inst, LaneOp, Operand, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::{reg, same};
use support::word;

/// -4, as a word.
const FOUR_DOWN: u64 = u64::MAX - 3;

/// The register from which a move into this class brought the word, or its own.
pub fn before_move(w: &Walk, word: Reg, class: Class) -> Reg
    requires { WalkOk w.now × Live (out_of w.now) (Operand.Reg word) }
    ensures { Moved_ w.now word result }
{
    let Inst::Move { src, .. } = def(w.out, &w.t.values, reg(word)) else {
        return word;
    };
    let Operand::Reg { reg: from } = src else {
        return word;
    };
    let key = Key::Moved { class, src };
    match w.t.table.find(&w.analyses.dom, &key, w.block) {
        Some(found) if same(found, reg(word)) => from,
        _ => word,
    }
}

/// What a load gives now, if a register of the class has it.
pub fn loaded(w: &Walk, class: Class, width: Width, addr: Addr) -> Option<Operand>
    requires { WalkOk w.now }
    ensures { WordIs w.now width addr result }
{
    let key = Key::Load {
        w: width,
        addr,
        class,
        version: w.version.nth,
    };
    w.t.table.find(&w.analyses.dom, &key, w.block)
}

fn spread(line: Line, word: Operand, lane: u8) -> Line
    ensures { result ≡ record { op = LaneOp.Pick lane lane; w = line.w; lhs = word; rhs = word } }
{
    Line {
        op: LaneOp::Pick {
            low: lane,
            high: lane,
        },
        w: line.w,
        lhs: word,
        rhs: word,
    }
}

/// The splat from the vector register that a move took the word from, if the lane is half that
/// word.
fn from_register(w: &Walk, line: Line, lane: Reg) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) (Operand.Reg lane) }
    ensures { SpreadsIf w.now line lane result }
{
    let (word, nth) = match def(w.out, &w.t.values, reg(lane)) {
        Inst::Zext {
            from: Width::W32,
            src,
            ..
        } => (src, 0),
        Inst::Bin {
            op: BinOp::Shr,
            s: Size::S64,
            lhs: Operand::Reg { reg: src },
            rhs: Operand::Imm { bits: 32 },
            ..
        } => (src, 1),
        _ => return None,
    };
    let from = before_move(w, word, Class::Int);
    if let Class::Int = class(w.out, from) {
        return None;
    }
    Some(spread(line, reg(from), nth))
}

pub fn is_spread(op: VectorOp) -> bool
    ensures { T result → Spreads op }
{
    match op {
        VectorOp::SpreadLow => true,
        VectorOp::SpreadHigh => true,
        _ => false,
    }
}

/// The same splat, of the number before it was extended: a splat reads one lane of it.
fn of_extended(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    let LaneOp::Vector { op } = line.op else {
        return None;
    };
    if !is_spread(op) {
        return None;
    }
    let lane = unextended(w.out, &w.t.values, line.w, line.rhs);
    if same(lane, line.rhs) {
        return None;
    }
    Some(Line {
        op: line.op,
        w: line.w,
        lhs: lane,
        rhs: lane,
    })
}

/// The same splat, from the word or the number that holds the lane.
pub fn from_word(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    let LaneOp::Pick { low: 0, high: 0 } = line.op else {
        return of_extended(w, line);
    };
    let Operand::Reg { reg: held } = line.lhs else {
        return None;
    };
    if let Some(word) = cleared::word_of(w, line.lhs) {
        return Some(spread(line, word, 0));
    }
    if let Some(found) = from_pick(w, line) {
        return Some(found);
    }
    let lane = before_move(w, held, Class::Float);
    if let Some(found) = from_register(w, line, lane) {
        return Some(found);
    }
    let Inst::Load { addr, .. } = def(w.out, &w.t.values, reg(lane)) else {
        return None;
    };
    let Some(now) = loaded(w, class(w.out, lane), Width::W32, addr) else {
        return None;
    };
    if !same(now, reg(lane)) {
        return None;
    }
    if let Some(word) = loaded(w, Class::Float, Width::W64, addr) {
        return Some(spread(line, word, 0));
    }
    let Step::To { addr: below } = offset_addr(addr.base, addr.index, addr.disp, FOUR_DOWN) else {
        return None;
    };
    match loaded(w, Class::Float, Width::W64, below) {
        Some(word) => Some(spread(line, word, 1)),
        None => None,
    }
}

/// A lane of 32 bits: the low one or the `high` one of the word.
#[derive(Clone, Copy)]
pub struct Place {
    pub word: Operand,
    pub high: bool,
}

fn place_of(line: Line, nth: u8) -> Place
    requires { nth < 4 }
    ensures { PlaceOf line nth result }
{
    Place {
        word: if nth < 2 { line.lhs } else { line.rhs },
        high: nth % 2 == 1,
    }
}

/// Where the pick that wrote the word took the lane from.
fn picked_from(w: &Walk, at: Place) -> Option<Place>
    requires { WalkOk w.now × Live (out_of w.now) at.word }
    ensures { PickedFrom w.now at result }
{
    let line = defined(w, at.word)?;
    let LaneOp::Pick { low, high } = line.op else {
        return None;
    };
    if low >= 4 || high >= 4 {
        return None;
    }
    Some(place_of(line, if at.high { high } else { low }))
}

/// The splat from the word from which a pick took the lane.
fn from_pick(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs }
    ensures { line.op ≡ LaneOp.Pick 0 0 → SameIf w.now line result }
{
    let (word, high) = (line.lhs, false);
    let from = picked_from(w, Place { word, high })?;
    if from.high {
        Some(spread(line, from.word, 1))
    } else {
        Some(spread(line, from.word, 0))
    }
}

/// The word whose lanes the line puts back where they were before other picks moved them.
pub fn put_back(w: &Walk, line: Line) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { Undone w.now line result }
{
    let LaneOp::Pick { low, high } = line.op else {
        return None;
    };
    if low >= 4 || high >= 4 {
        return None;
    }
    let first = picked_from(w, place_of(line, low))?;
    let second = picked_from(w, place_of(line, high))?;
    if same(first.word, second.word) && !first.high && second.high {
        Some(first.word)
    } else {
        None
    }
}

const UPPER_SWAPPED: LaneOp = LaneOp::Pick { low: 3, high: 2 };

const LOWER_SWAPPED: LaneOp = LaneOp::Pick { low: 1, high: 0 };

/// A line that reads the upper of two words which one shuffle gives. The line on the lower word is
/// written first, if it comes later, so that the two stand side by side.
pub fn after_lower(w: &mut Walk, dst: Reg, line: Line) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
    }
    ensures { AfterLower w.old w.new dst line result }
{
    let LaneOp::Each { .. } = line.op else {
        return None;
    };
    let upper = defined(w, line.rhs)?;
    if !lanes::same(upper.op, UPPER_SWAPPED) {
        return None;
    }
    let key = Key::Lanes {
        op: LOWER_SWAPPED,
        w: upper.w,
        class: Class::Float,
        lhs: upper.lhs,
        rhs: upper.rhs,
    };
    let lower = w.t.table.find(&w.analyses.dom, &key, w.block)?;
    let other = beside::later(w, dst, lower)?;
    // The other operands are read as the words of one register too.
    let key = Key::Lanes {
        op: LOWER_SWAPPED,
        w: upper.w,
        class: Class::Float,
        lhs: other.lhs,
        rhs: line.lhs,
    };
    let read = w.t.table.find(&w.analyses.dom, &key, w.block)?;
    let lhs = defined(w, read)?.lhs;
    numbered(
        w,
        Dest::Fresh,
        Line {
            lhs,
            rhs: lower,
            ..line
        },
    );
    Some(numbered(w, Dest::Reg { reg: dst }, line))
}

/// The nth of the four lanes of 32 bits of two words.
fn lane(lhs: u64, rhs: u64, nth: u8) -> u64
    requires { nth < 4 }
    ensures { result ≡ of_four lhs rhs nth }
{
    let holder = if nth < 2 { lhs } else { rhs };
    word::low(Width::W32, holder >> (32 * (nth % 2)))
}

/// The word that the line picks, if both of its operands are constants.
pub fn of_constants(v: &Values, line: Line) -> Option<u64>
    requires { InTable line.lhs × InTable line.rhs }
    ensures { PicksKnown v.now line result }
{
    let LaneOp::Pick { low, high } = line.op else {
        return None;
    };
    let lhs = v.known_of(line.lhs);
    let rhs = v.known_of(line.rhs);
    if low >= 4 || high >= 4 || !lhs.is_exact() || !rhs.is_exact() {
        return None;
    }
    Some(lane(lhs.lo, rhs.lo, low) | lane(lhs.lo, rhs.lo, high) << 32)
}
