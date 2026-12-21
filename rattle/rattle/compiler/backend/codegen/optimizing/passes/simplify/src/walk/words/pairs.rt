// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Numbers of two words. Where two of them add up to less than 2^128, the tests for overflow of
//! their sum are decided.

ghost {
  from Rattle.simplify.specs.Rules.Pairs use
    Below as Below_, CarriedBy, Clears, Decided, Fills, Fit, LiveLong, Splits, StaysAbove, SumOf,
    Sums, WithCarry, Wraps, bound_levels, bounding
};
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_ };
ghost { from Rattle.stack.specs.Machine use lifted };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

pub mod steps;

use crate::values::known::Truth;
use crate::walk::tables::values::{Values, def};
use crate::walk::words::products::{Pair, operands};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Test, UnOp};
use mid_func::operand::{imm, reg, same};
use shallow::{FixedStack, Nested, run};
use stack::Step;

/// The number `high * 2^64 + low`.
#[derive(Clone, Copy)]
struct Long {
    low: Operand,
    high: Operand,
}

#[derive(Clone, Copy)]
struct Two {
    x: Operand,
    y: Operand,
}

/// What the operation complements.
fn complemented(out: &Func, v: &Values, a: Operand) -> Option<Operand>
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { IfSome result (Fills out.now v.now a) }
{
    match def(out, v, a) {
        Inst::Un {
            op: UnOp::Not,
            s: Size::S64,
            src,
            ..
        } => Some(reg(src)),
        _ => None,
    }
}

/// The words whose sum wraps just where `lesser` is below `greater`.
fn wrapping(out: &Func, v: &Values, lesser: Operand, greater: Operand) -> Option<Two>
    requires { Readable_ out.now v.now × Live out.now lesser × Live out.now greater }
    ensures { IfSome result (Wraps out.now v.now lesser greater) }
{
    if let Some(x) = complemented(out, v, lesser) {
        return Some(Two { x, y: greater });
    }
    let Pair::Of { x, y } = operands(out, v, BinOp::Add, lesser) else {
        return None;
    };
    if same(greater, x) {
        return Some(Two { x, y });
    }
    if same(greater, y) {
        Some(Two { x, y })
    } else {
        None
    }
}

/// The words of whose sum the flag is the carry.
fn carried(out: &Func, v: &Values, flag: Operand) -> Option<Two>
    requires { Readable_ out.now v.now × Live out.now flag }
    ensures { IfSome result (CarriedBy out.now v.now flag) }
{
    let Inst::Set { test, .. } = def(out, v, flag) else {
        return None;
    };
    match test {
        Test::Int {
            cond: Cond::Ult,
            w: Width::W64,
            lhs,
            rhs,
        } => wrapping(out, v, lhs, rhs),
        Test::Int {
            cond: Cond::Ugt,
            w: Width::W64,
            lhs,
            rhs,
        } => wrapping(out, v, rhs, lhs),
        _ => None,
    }
}

fn is_made(out: &Func, v: &Values, op: BinOp, a: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now a }
{
    matches!(operands(out, v, op, a), Pair::Of { .. })
}

/// Whether the flag is the carry out of the sum `low`.
fn leaves(out: &Func, v: &Values, flag: Operand, low: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now flag × Live out.now low }
{
    let Some(terms) = carried(out, v, flag) else {
        return false;
    };
    is_sum_of(out, v, low, terms)
}

/// Whether the two look to be the words of one number.
fn belong(out: &Func, v: &Values, low: Operand, high: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now low × Live out.now high }
{
    if let Pair::Of { x, y } = operands(out, v, BinOp::Add, high) {
        return leaves(out, v, x, low) || leaves(out, v, y, low);
    }
    leaves(out, v, high, low)
        || (is_made(out, v, BinOp::Mul, low) && is_made(out, v, BinOp::MulHigh, high))
}

fn is_sum_of(out: &Func, v: &Values, sum: Operand, terms: Two) -> bool
    requires { Readable_ out.now v.now × Live out.now sum }
    ensures { T result → SumOf out.now v.now sum terms }
{
    let Pair::Of { x, y } = operands(out, v, BinOp::Add, sum) else {
        return false;
    };
    if same(x, terms.x) && same(y, terms.y) {
        return true;
    }
    same(x, terms.y) && same(y, terms.x)
}

/// The high words that go with the low words and add up to `rest`.
fn split(out: &Func, v: &Values, rest: Operand, lows: Two) -> Two
    requires {
        Readable_ out.now v.now × Live out.now rest × Live out.now lows.x × Live out.now lows.y
    }
    ensures { Splits out.now v.now rest result }
{
    let zero = imm(0);
    if belong(out, v, lows.x, rest) {
        return Two { x: rest, y: zero };
    }
    if belong(out, v, lows.y, rest) {
        return Two { x: zero, y: rest };
    }
    let Pair::Of { x, y } = operands(out, v, BinOp::Add, rest) else {
        return Two { x: rest, y: zero };
    };
    if belong(out, v, lows.x, y) || belong(out, v, lows.y, x) {
        Two { x: y, y: x }
    } else {
        Two { x, y }
    }
}

/// A high word as the sum of two high words and the carry of their low words.
#[derive(Clone, Copy)]
struct Summed {
    lows: Two,
    highs: Two,
    /// The sum of the high words.
    rest: Operand,
}

fn with_carry(out: &Func, v: &Values, rest: Operand, carry: Operand) -> Option<Summed>
    requires { Readable_ out.now v.now × Live out.now rest × Live out.now carry }
    ensures { IfSome result (WithCarry out.now v.now rest carry) }
{
    let lows = carried(out, v, carry)?;
    let highs = split(out, v, rest, lows);
    Some(Summed { lows, highs, rest })
}

fn summed(out: &Func, v: &Values, high: Operand) -> Option<Summed>
    requires { Readable_ out.now v.now × Live out.now high }
    ensures { IfSome result (Sums out.now v.now high) }
{
    let Pair::Of { x, y } = operands(out, v, BinOp::Add, high) else {
        return with_carry(out, v, imm(0), high);
    };
    if let Some(found) = with_carry(out, v, x, y) {
        return Some(found);
    }
    with_carry(out, v, y, x)
}

/// How many sums a question looks through.
const MAX_DEPTH: u32 = 3;

const LEVELS: usize = MAX_DEPTH as usize;

const WORD: u128 = 1 << 64;

#[derive(Clone, Copy)]
struct Ask {
    of: Long,
    depth: u32,
}

#[derive(Clone, Copy)]
enum Awaited {
    First { second: Long },
    Second { first: u128 },
}

#[derive(Clone, Copy)]
struct Waiting {
    ask: Ask,
    known: u128,
    on: Awaited,
}

/// The search for a number that a pair of words is not above.
#[derive(Drop)]
struct Bounds<'a, 'b> {
    out: &'a Func,
    v: &'b Values,
}

fn by_ranges(out: &Func, v: &Values, of: Long) -> u128
    requires { Readable_ out.now v.now × LiveLong out.now of }
    ensures { Below_ out.now v.now of result }
{
    v.known_of(of.high).hi as u128 * WORD + v.known_of(of.low).hi as u128
}

fn as_product(out: &Func, v: &Values, of: Long) -> Option<u128>
    requires { Readable_ out.now v.now × LiveLong out.now of }
    ensures { IfSome result (Below_ out.now v.now of) }
{
    let Pair::Of { x, y } = operands(out, v, BinOp::Mul, of.low) else {
        return None;
    };
    let Pair::Of { x: a, y: b } = operands(out, v, BinOp::MulHigh, of.high) else {
        return None;
    };
    if !same(x, a) || !same(y, b) {
        return None;
    }
    Some(v.known_of(x).hi as u128 * v.known_of(y).hi as u128)
}

impl<'a, 'b> Nested<Ask> for Bounds<'a, 'b> {
    type Frame = Waiting;

    type Value = u128;

    ghost contract = { lifted bounding };

    ghost levels = { bound_levels };

    fn start(&mut self, ask: Ask) -> Step<Ask, Waiting, u128> {
        if let Some(most) = as_product(self.out, self.v, ask.of) {
            return Step::Done(most);
        }
        let known = by_ranges(self.out, self.v, ask.of);
        if ask.depth == 0 {
            return Step::Done(known);
        }
        let Some(s) = summed(self.out, self.v, ask.of.high) else {
            return Step::Done(known);
        };
        if !is_sum_of(self.out, self.v, ask.of.low, s.lows) {
            return Step::Done(known);
        }
        let (of, second) = (first_of(s.lows, s.highs), second_of(s.lows, s.highs));
        let depth = ask.depth - 1;
        let on = Awaited::First { second };
        Step::Call(Ask { of, depth }, Waiting { ask, known, on })
    }

    fn resume(&mut self, waiting: Waiting, found: u128) -> Step<Ask, Waiting, u128> {
        let (ask, known) = (waiting.ask, waiting.known);
        match waiting.on {
            Awaited::First { second: of } => {
                let depth = ask.depth - 1;
                let on = Awaited::Second { first: found };
                Step::Call(Ask { of, depth }, Waiting { ask, known, on })
            }
            Awaited::Second { first } if first <= u128::MAX - found && first + found <= known =>
                Step::Done(first + found),
            Awaited::Second { .. } => Step::Done(known),
        }
    }
}

fn first_of(lows: Two, highs: Two) -> Long
    ensures { (result.low ≡ lows.x) × (result.high ≡ highs.x) }
{
    Long {
        low: lows.x,
        high: highs.x,
    }
}

fn second_of(lows: Two, highs: Two) -> Long
    ensures { (result.low ≡ lows.y) × (result.high ≡ highs.y) }
{
    Long {
        low: lows.y,
        high: highs.y,
    }
}

fn most(out: &Func, v: &Values, of: Long) -> u128
    requires { Readable_ out.now v.now × LiveLong out.now of }
    ensures { Below_ out.now v.now of result }
{
    let mut bounds = Bounds { out, v };
    let depth = MAX_DEPTH;
    run(
        &mut bounds,
        Ask { of, depth },
        FixedStack::<_, LEVELS>::new(),
    )
}

/// Whether the two numbers add up to less than 2^128.
fn fit(out: &Func, v: &Values, lows: Two, highs: Two) -> bool
    requires {
        Readable_ out.now v.now
        × Live out.now lows.x
        × Live out.now lows.y
        × Live out.now highs.x
        × Live out.now highs.y
    }
    ensures { T result → Fit out.now v.now lows highs }
{
    let first = most(out, v, first_of(lows, highs));
    first <= u128::MAX - most(out, v, second_of(lows, highs))
}

/// Whether `high` takes a carry with no wrap, so that it is not below `term`.
fn stays_above(out: &Func, v: &Values, high: Operand, term: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now high × Live out.now term }
    ensures { T result → StaysAbove out.now v.now high term }
{
    let Some(s) = summed(out, v, high) else {
        return false;
    };
    same(term, s.rest) && fit(out, v, s.lows, s.highs)
}

pub fn decide(out: &Func, v: &Values, test: Test) -> Truth
    requires { Readable_ out.now v.now × LiveTest out.now test }
    ensures { Decided out.now v.now test result }
{
    match test {
        Test::Int {
            cond: Cond::Ult,
            w: Width::W64,
            lhs,
            rhs,
        } if stays_above(out, v, lhs, rhs) => Truth::Fails,
        Test::Int {
            cond: Cond::Uge,
            w: Width::W64,
            lhs,
            rhs,
        } if stays_above(out, v, lhs, rhs) => Truth::Holds,
        _ => Truth::Unknown,
    }
}

/// The word that fills up to all ones what is equal to `a`.
fn filling(out: &Func, v: &Values, a: Operand) -> Option<Operand>
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { IfSome result (Fills out.now v.now a) }
{
    if let Operand::Imm { bits } = a {
        return Some(imm(!bits));
    }
    complemented(out, v, a)
}

/// Whether the flag is 0 where `high` is equal to `full`. The high words then add up to all ones,
/// and the flag is the carry of the low words of a sum that fits.
fn leaves_no_room(out: &Func, v: &Values, high: Operand, full: Operand, flag: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now high × Live out.now full × Live out.now flag }
    ensures { T result → Clears out.now v.now high full flag }
{
    let Some(other) = filling(out, v, full) else {
        return false;
    };
    let Some(lows) = carried(out, v, flag) else {
        return false;
    };
    if fit(out, v, lows, Two { x: high, y: other }) {
        return true;
    }
    fit(out, v, lows, Two { x: other, y: high })
}

/// Whether the flag is 0 where the two words are equal.
pub fn clears(out: &Func, v: &Values, a: Operand, b: Operand, flag: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now a × Live out.now b × Live out.now flag }
    ensures { T result → Clears out.now v.now a b flag }
{
    if leaves_no_room(out, v, a, b, flag) {
        return true;
    }
    leaves_no_room(out, v, b, a, flag)
}
