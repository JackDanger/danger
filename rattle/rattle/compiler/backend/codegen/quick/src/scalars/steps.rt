// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Short programs on words, and the code for one.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.flat.specs.Adding use Appends, Has, ideal };
ghost { from Rattle.flat.specs.Internal.Composed use AreAllWords, AreHeld };
ghost { from Rattle.flat.specs.Internal.Existing use GivesExisting, IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.Internal.Fine use AreFine, AreWords, IsSide, Makes };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Operating.Programs use
    DoesStep, IsLeast, OnThree, OnTwo, RunsProgram, applied, can_follow, can_run, carried,
    gives_first, gives_second, has_code, is_word, over, over_long, tested, tests_words
};
ghost { from Rattle.flat.specs.Internal.Scalars use Grows, IsWordType };
ghost { from Rattle.flat_ir.types use Kind };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleLists.Greatest use greatest };

use crate::builder::Builder;
use crate::data::Type;
use crate::fold;
use crate::fold::arithmetic::{alu, divide, multiply, shift};
use crate::fold::bytes::{compare, extend};
use crate::scalars::clamping::pick;
use crate::scalars::composed::high;
use crate::scalars::counts::{count, leading_zeros};
use flat_ir::*;
use mid::BinOp;

/// It names earlier words by their places. The operands come first.
#[derive(Clone, Copy)]
pub enum Step {
    Number(u64),
    /// How many bits the program's type has.
    Bits,
    Again(u8),
    /// The word of its low bytes, as a number of the program's type.
    Wrap(u8),
    Apply(BinOp, u8, u8),
    /// It gives 0 or 1.
    Test(u8, u8, u8),
    /// The third word if the first two pass the test, and else the fourth.
    Pick(u8, u8, u8, u8, u8),
    /// How many zeros lead.
    Leading(u8),
    /// What `Kind::Count` gives with this `x`.
    Count(u8, u8),
    /// The quotient without signs, or 0 if the divisor is.
    Over(u8, u8),
    /// The high and the low word over the third, or the low word if the quotient is too large.
    OverLong(u8, u8, u8),
    /// The first word, and one more if the second is below the third.
    Carry(u8, u8, u8),
}

/// Gives the last two words.
pub fn run(b: &mut Builder, ty: Type, steps: &[Step], operands: &[Value]) -> (Value, Value)
    requires given { IsTrue (can_run (length operands.now) steps.now) × IsWordType ty }
    requires exist { IsIndexed b.old × (greatest suc operands.now ≤ length b.old.ops) }
    ensures meaning {
        Has b.old 0 × AreHeld b.old operands.now
        → Grows b.old b.new result.1
          × RunsProgram b.old b.new ty steps.now operands.now result.0 result.1
    }
    ensures fine {
        AreFine b.old
        → AreAllWords b.old operands.now
        → Makes b.old b.new false result.1 × IsSide b.new false result.0
    }
    ensures exists { GivesExisting b.old b.new result.1 × ValueExists b.new result.0 }
    ensures flows { KeepsFlow b.old b.new }
{
    let mut values = Vec::with_capacity(32);
    values.extend_from_slice(operands);
    for &next in steps {
        let value = step(b, ty, next, &values);
        values.push(value);
    }
    (values[values.len() - 2], values[values.len() - 1])
}

fn step(b: &mut Builder, ty: Type, step: Step, values: &[Value]) -> Value
    requires given { IsTrue (can_follow (length values.now) step) × IsWordType ty }
    requires exist { IsIndexed b.old × (greatest suc values.now ≤ length b.old.ops) }
    ensures meaning {
        Has b.old 0 × AreHeld b.old values.now
        → Grows b.old b.new result × DoesStep b.old b.new ty result step values.now
    }
    ensures fine { AreFine b.old → AreAllWords b.old values.now → Makes b.old b.new false result }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    match step {
        Step::Number(word) => fold::constant(b, word),
        Step::Bits => fold::constant(b, ty.width() as u64 * 8),
        Step::Again(from) => values[from as usize],
        Step::Wrap(from) => extend(b, values[from as usize], ty.width(), ty.is_signed()),
        Step::Apply(operator, left, right) => {
            apply(b, operator, values[left as usize], values[right as usize])
        }
        Step::Test(condition, left, right) => {
            test(b, condition, values[left as usize], values[right as usize])
        }
        Step::Pick(condition, left, right, if_so, if_not) => {
            let holds = test(b, condition, values[left as usize], values[right as usize]);
            pick(b, holds, values[if_so as usize], values[if_not as usize])
        }
        Step::Leading(from) => leading_zeros(b, 8, values[from as usize]),
        Step::Count(which, from) => count(b, which, 8, values[from as usize]),
        Step::Over(left, right) => over(b, values[left as usize], values[right as usize]),
        Step::OverLong(high, low, by) => over_long(
            b,
            values[high as usize],
            values[low as usize],
            values[by as usize],
        ),
        Step::Carry(word, left, right) => carry(
            b,
            values[word as usize],
            values[left as usize],
            values[right as usize],
        ),
    }
}

fn test(b: &mut Builder, condition: u8, left: Value, right: Value) -> Value
    requires given { IsTrue (tests_words condition) }
    requires exist { IsIndexed b.old × ValueExists b.old left × ValueExists b.old right }
    ensures meaning {
        Has b.old left × Has b.old right
        → Grows b.old b.new result × OnTwo b.old b.new result left right (tested condition)
    }
    ensures fine { AreFine b.old → AreWords b.old left right → Makes b.old b.new false result }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if never_holds(b, condition, left, right) {
        fold::constant(b, 0)
    } else {
        compare(b, condition, 8, left, right)
    }
}

/// A test or a sum that folds is made apart.
fn carry(b: &mut Builder, word: Value, left: Value, right: Value) -> Value
    requires {
        IsIndexed b.old × ValueExists b.old word × ValueExists b.old left × ValueExists b.old right
    }
    ensures meaning {
        Has b.old word × Has b.old left × Has b.old right
        → Grows b.old b.new result × OnThree b.old b.new result word left right carried
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old false word × AreWords b.old left right
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if is_known(b, word) || is_known(b, left) || never_holds(b, BELOW, left, right) {
        let flag = test(b, BELOW, left, right);
        return apply(b, BinOp::Add, word, flag);
    }
    b.push(Op {
        c: right,
        ..op(Kind::Carry, 8, 0, 8, word, left)
    })
}

fn is_known(b: &Builder, value: Value) -> bool
    requires { IsIndexed b.now × ValueExists b.now value }
{
    fold::bits(b, value).is_some()
}

fn over(b: &mut Builder, left: Value, right: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old left × ValueExists b.old right }
    ensures meaning {
        Has b.old left × Has b.old right
        → Grows b.old b.new result × OnTwo b.old b.new result left right over
    }
    ensures fine { AreFine b.old → AreWords b.old left right → Makes b.old b.new false result }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let zero = fold::constant(b, 0);
    let is_zero = compare(b, EQUAL, 8, right, zero);
    let divisor = alu(b, OR, 8, right, is_zero);
    let quotient = divide(b, 0, 8, left, divisor);
    pick(b, is_zero, zero, quotient)
}

fn over_long(b: &mut Builder, high: Value, low: Value, divisor: Value) -> Value
    requires {
        IsIndexed b.old × ValueExists b.old high × ValueExists b.old low × ValueExists b.old divisor
    }
    ensures meaning {
        Has b.old high × Has b.old low × Has b.old divisor
        → Grows b.old b.new result × OnThree b.old b.new result high low divisor over_long
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old false high × AreWords b.old low divisor
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let (zero, one) = (fold::constant(b, 0), fold::constant(b, 1));
    let fits = compare(b, BELOW, 8, high, divisor);
    let (above, by) = (pick(b, fits, high, zero), pick(b, fits, divisor, one));
    b.push(Op {
        c: above,
        ..op(Kind::DivideLong, 8, 0, 8, low, by)
    })
}

#[inline(always)]
fn never_holds(b: &Builder, condition: u8, left: Value, right: Value) -> bool
    requires { IsIndexed b.now × ValueExists b.now left × ValueExists b.now right }
    ensures {
        IsTrue result
        → ((condition ≡ 2) × IsLeast b.now right left)
          ⊎ ((condition ≡ 7) × IsLeast b.now left right)
    }
{
    match condition {
        BELOW => is_least(b, right, left),
        ABOVE => is_least(b, left, right),
        _ => false,
    }
}

/// Whether the first word is known to be no greater than the other.
#[inline(always)]
fn is_least(b: &Builder, value: Value, other: Value) -> bool
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures { IsTrue result → IsLeast b.now value other }
{
    value == other || is(fold::bits(b, value), 0)
}

fn apply(b: &mut Builder, operator: BinOp, left: Value, right: Value) -> Value
    requires given { IsTrue (has_code operator) }
    requires exist { IsIndexed b.old × ValueExists b.old left × ValueExists b.old right }
    ensures meaning {
        Has b.old left × Has b.old right
        → Grows b.old b.new result × OnTwo b.old b.new result left right (applied operator)
    }
    ensures fine { AreFine b.old → AreWords b.old left right → Makes b.old b.new false result }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let (first, second) = (fold::bits(b, left), fold::bits(b, right));
    if gives_first(operator, first, second) {
        return left;
    } else if gives_second(operator, first, second) {
        return right;
    }
    match operator {
        BinOp::Add => alu(b, ADD, 8, left, right),
        BinOp::Sub => alu(b, SUB, 8, left, right),
        BinOp::And => alu(b, AND, 8, left, right),
        BinOp::Or => alu(b, OR, 8, left, right),
        BinOp::Xor => alu(b, XOR, 8, left, right),
        BinOp::Mul => multiply(b, 8, left, right),
        BinOp::MulHigh => high(b, left, right),
        BinOp::MulHighSigned => signed_high(b, left, right),
        BinOp::Shl => shift(b, SHL, 8, left, right),
        BinOp::Shr => shift(b, SHR, 8, left, right),
        BinOp::Sar => shift(b, SAR, 8, left, right),
        _ => unreachable!(),
    }
}

fn signed_high(b: &mut Builder, left: Value, right: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old left × ValueExists b.old right }
    ensures meaning { Appends b.old b.new (ideal Kind.MultiplyHigh 8 1 left right 0) result }
    ensures fine { AreFine b.old → AreWords b.old left right → Makes b.old b.new false result }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(op(Kind::MultiplyHigh, 8, SIGNED, 8, left, right))
}

/// Whether the result is the first operand, given what is known of the two.
#[total]
fn gives_first(operator: BinOp, first: Option<u64>, second: Option<u64>) -> bool
    ensures { result ≡ gives_first operator first second }
{
    match operator {
        BinOp::Add | BinOp::Or | BinOp::Xor | BinOp::Sub => is(second, 0),
        BinOp::And => is(first, 0) || is(second, u64::MAX),
        BinOp::Sar => is(first, 0) || is(first, u64::MAX),
        _ => is(first, 0),
    }
}

#[total]
fn gives_second(operator: BinOp, first: Option<u64>, second: Option<u64>) -> bool
    ensures { result ≡ gives_second operator first second }
{
    match operator {
        BinOp::Add | BinOp::Or | BinOp::Xor => is(first, 0),
        BinOp::And => is(second, 0) || is(first, u64::MAX),
        BinOp::Mul | BinOp::MulHigh => is(second, 0),
        _ => false,
    }
}

#[inline(always)]
#[total]
fn is(known: Option<u64>, word: u64) -> bool
    ensures { result ≡ is_word known word }
{
    match known {
        Some(bits) => bits == word,
        None => false,
    }
}
