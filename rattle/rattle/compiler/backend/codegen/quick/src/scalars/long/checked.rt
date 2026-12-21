// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sums, differences and products of integers of 128 bits that tell or stop at an overflow, and
//! the lesser and the greater of two. None has a branch.

ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Operating.Halves.Checked use
    Checks, GivesThree, chooses, unless_set
};
ghost {
  from Rattle.flat.specs.Internal.Operating.Halves.Division use
    AllExist, GivesBoth, Halve, OnPairs, pair_at
};
ghost { from Rattle.mid.types use BinOp };
ghost { use Rattle.o3_words.specs.Long };
ghost { from RattleLemmas.Tests use IsTrue, if◌then◌else◌ };
ghost { from native.List use get_or };

mod programs;

use super::division::{self, Pair, negated_by, run};
use crate::builder::Builder;
use flat_ir::*;
use mid::BinOp;
use mir::{BinaryOp, Mode, WideOp};

/// The wrapped result, and 1 if the exact one is out of range.
pub type Checked = (Pair, Value);

/// Whether the result is one of two integers.
#[total]
pub fn chooses(operator: BinaryOp) -> bool
    ensures { result ≡ chooses operator }
{
    matches!(
        operator,
        BinaryOp::Add(Mode::Saturating)
            | BinaryOp::Sub(Mode::Saturating)
            | BinaryOp::Mul(Mode::Saturating)
            | BinaryOp::Min(Mode::Strict)
            | BinaryOp::Max(Mode::Strict)
    )
}

pub fn choose(b: &mut Builder, operator: BinaryOp, is_signed: bool, x: Pair, y: Pair) -> Pair
    requires given { IsTrue (chooses operator) }
    requires exist { AllExist b.old [ x.0, x.1, y.0, y.1 ] }
    ensures meaning { OnPairs b.old b.new x y result (Long.binary operator is_signed) }
    ensures exists { GivesBoth b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    match operator {
        BinaryOp::Add(Mode::Saturating) => saturating_sum(b, is_signed, x, y),
        BinaryOp::Sub(Mode::Saturating) => saturating_difference(b, is_signed, x, y),
        BinaryOp::Mul(Mode::Saturating) => saturating_product(b, is_signed, x, y),
        BinaryOp::Min(_) => least(b, is_signed, x, y),
        BinaryOp::Max(_) => greatest(b, is_signed, x, y),
        _ => unreachable!(),
    }
}

/// What it computes, if it tells of an overflow.
#[total]
pub fn flagged(operator: WideOp) -> Option<BinOp>
    ensures { result ≡ Long.flagged operator }
{
    match operator {
        WideOp::OverflowingAdd => Some(BinOp::Add),
        WideOp::OverflowingSub => Some(BinOp::Sub),
        WideOp::OverflowingMul => Some(BinOp::Mul),
        _ => None,
    }
}

/// For `Add`, `Sub` or else `Mul`.
pub fn overflowing(b: &mut Builder, op: BinOp, is_signed: bool, x: Pair, y: Pair) -> Checked
    requires { AllExist b.old [ x.0, x.1, y.0, y.1 ] }
    ensures meaning { Checks b.old b.new x y result (Long.checked op is_signed) }
    ensures exists { GivesThree b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    match op {
        BinOp::Add => sum(b, is_signed, x, y),
        BinOp::Sub => difference(b, is_signed, x, y),
        _ => product(b, is_signed, x, y),
    }
}

fn sum(b: &mut Builder, is_signed: bool, x: Pair, y: Pair) -> Checked
    requires { AllExist b.old [ x.0, x.1, y.0, y.1 ] }
    ensures meaning { Checks b.old b.new x y result (Long.checked BinOp.Add is_signed) }
    ensures exists { GivesThree b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if is_signed {
        let sum = run(b, super::programs::sum(), &[x.0, x.1, y.0, y.1]);
        let flag = run(b, programs::differs_from_both(), &[sum.1, x.1, y.1]).1;
        return (sum, flag);
    }
    let (low, upper) = run(b, programs::parts_of_sum(), &[x.0, x.1, y.0, y.1]);
    let (high, flag) = run(b, programs::carried_sum(), &[x.0, x.1, low, upper]);
    ((low, high), flag)
}

fn difference(b: &mut Builder, is_signed: bool, x: Pair, y: Pair) -> Checked
    requires { AllExist b.old [ x.0, x.1, y.0, y.1 ] }
    ensures meaning { Checks b.old b.new x y result (Long.checked BinOp.Sub is_signed) }
    ensures exists { GivesThree b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let rest = run(b, super::programs::difference(), &[x.0, x.1, y.0, y.1]);
    if is_signed {
        let flag = run(b, programs::differs_from_both(), &[x.1, y.1, rest.1]).1;
        return (rest, flag);
    }
    let flag = run(b, programs::is_below(), &[x.0, x.1, y.0, y.1]).1;
    (rest, flag)
}

fn product(b: &mut Builder, is_signed: bool, x: Pair, y: Pair) -> Checked
    requires { AllExist b.old [ x.0, x.1, y.0, y.1 ] }
    ensures meaning { Checks b.old b.new x y result (Long.checked BinOp.Mul is_signed) }
    ensures exists { GivesThree b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if !is_signed {
        return natural_product(b, x, y);
    }
    let left = negated_by(b, x.1, x);
    let right = negated_by(b, y.1, y);
    let (size, spills) = natural_product(b, left, right);
    let sign = division::sign(b, x.1, y.1);
    let product = negated_by(b, sign, size);
    let parts = [size.0, size.1, spills, sign, product.1];
    let flag = run(b, programs::is_turned(), &parts).1;
    (product, flag)
}

fn natural_product(b: &mut Builder, x: Pair, y: Pair) -> Checked
    requires { AllExist b.old [ x.0, x.1, y.0, y.1 ] }
    ensures meaning { Checks b.old b.new x y result Long.natural_product }
    ensures exists { GivesThree b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let (low, upper) = run(b, programs::low_product(), &[x.0, y.0]);
    let (high, flag) = run(b, programs::high_product(), &[x.0, x.1, y.0, y.1, upper]);
    ((low, high), flag)
}

fn saturating_sum(b: &mut Builder, is_signed: bool, x: Pair, y: Pair) -> Pair
    requires { AllExist b.old [ x.0, x.1, y.0, y.1 ] }
    ensures meaning { OnPairs b.old b.new x y result (Long.saturating BinOp.Add is_signed) }
    ensures exists { GivesBoth b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let (wrapped, flag) = sum(b, is_signed, x, y);
    let end = end_for(b, is_signed, x.1, u64::MAX);
    clamped(b, wrapped, flag, end)
}

fn saturating_difference(b: &mut Builder, is_signed: bool, x: Pair, y: Pair) -> Pair
    requires { AllExist b.old [ x.0, x.1, y.0, y.1 ] }
    ensures meaning { OnPairs b.old b.new x y result (Long.saturating BinOp.Sub is_signed) }
    ensures exists { GivesBoth b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let (wrapped, flag) = difference(b, is_signed, x, y);
    let end = end_for(b, is_signed, x.1, 0);
    clamped(b, wrapped, flag, end)
}

fn saturating_product(b: &mut Builder, is_signed: bool, x: Pair, y: Pair) -> Pair
    requires { AllExist b.old [ x.0, x.1, y.0, y.1 ] }
    ensures meaning { OnPairs b.old b.new x y result (Long.saturating BinOp.Mul is_signed) }
    ensures exists { GivesBoth b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let (wrapped, flag) = product(b, is_signed, x, y);
    let sign = division::sign(b, x.1, y.1);
    let end = end_for(b, is_signed, sign, u64::MAX);
    clamped(b, wrapped, flag, end)
}

/// The end of the range with this word's sign. Without signs, both of its words are `word`.
fn end_for(b: &mut Builder, is_signed: bool, sign: Value, word: u64) -> Pair
    requires { AllExist b.old [ sign ] }
    ensures meaning {
        Halve b.old b.new
          [ sign ]
          result
          λ it. if is_signed then Long.extreme (get_or it 0 0) else Long.halves word word
    }
    ensures exists { GivesBoth b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if is_signed {
        return run(b, programs::extreme(), &[sign]);
    }
    run(b, &super::programs::numbers(word, word), &[sign])
}

fn clamped(b: &mut Builder, wrapped: Pair, flag: Value, end: Pair) -> Pair
    requires { AllExist b.old [ wrapped.0, wrapped.1, flag, end.0, end.1 ] }
    ensures meaning {
        Halve b.old b.new
          [ wrapped.0, wrapped.1, flag, end.0, end.1 ]
          result
          λ it. unless_set (get_or it 2 0) (pair_at it 0) (pair_at it 3)
    }
    ensures exists { GivesBoth b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let parts = [wrapped.0, wrapped.1, flag, end.0, end.1];
    run(b, programs::clamped(), &parts)
}

fn least(b: &mut Builder, is_signed: bool, x: Pair, y: Pair) -> Pair
    requires { AllExist b.old [ x.0, x.1, y.0, y.1 ] }
    ensures meaning { OnPairs b.old b.new x y result λ x y. Long.other_if_less is_signed y x x y }
    ensures exists { GivesBoth b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let steps = programs::other_if_less(is_signed);
    run(b, &steps, &[y.0, y.1, x.0, x.1, x.0, x.1, y.0, y.1])
}

fn greatest(b: &mut Builder, is_signed: bool, x: Pair, y: Pair) -> Pair
    requires { AllExist b.old [ x.0, x.1, y.0, y.1 ] }
    ensures meaning { OnPairs b.old b.new x y result λ x y. Long.other_if_less is_signed x y x y }
    ensures exists { GivesBoth b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let steps = programs::other_if_less(is_signed);
    run(b, &steps, &[x.0, x.1, y.0, y.1, x.0, x.1, y.0, y.1])
}
