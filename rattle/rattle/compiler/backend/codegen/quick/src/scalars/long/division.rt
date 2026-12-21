// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Division of integers of 128 bits. Branches skip what the divisor's width doesn't need.

ghost { from Rattle.flat.specs.Internal.Existing use GivesExisting };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Operating.Halves use one_word };
ghost {
  from Rattle.flat.specs.Internal.Operating.Halves.Division use
    AllExist, DividesPairs, GivesBoth, Halve, natural_quotient, natural_remainder, pair_at,
    quotient, remainder, unless
};
ghost { from Rattle.flat.specs.Internal.Operating.Programs use Carries, HasRun, Knows, can_run };
ghost { from Rattle.mid.types use BinOp };
ghost { from Rattle.o3_tracking.specs.Operations use whole };
ghost { use Rattle.o3_words.specs.Long };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_or };

mod programs;

use crate::builder::Builder;
use crate::data::WORD;
use crate::fold;
use crate::scalars::steps::{self, Step};
use flat_ir::*;

/// The low and the high word.
pub type Pair = (Value, Value);

/// `MIN / -1` wraps.
pub fn quotient<level l>(b: &mut Builder, is_signed: bool, x: Pair, y: Pair) -> Pair
where
    l >= 1,
    logic l
    requires { AllExist b.old [ x.0, x.1, y.0, y.1 ] }
    ensures meaning { DividesPairs b.old b.new x y result (quotient is_signed) }
    ensures exists { GivesBoth b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if !is_signed {
        return natural_quotient(b, x, y);
    }
    let dividend = negated_by(b, x.1, x);
    let divisor = negated_by(b, y.1, y);
    let quotient = natural_quotient(b, dividend, divisor);
    let sign = run(b, programs::sign(), &[x.1, y.1]);
    negated_by(b, sign.1, quotient)
}

pub fn remainder<level l>(b: &mut Builder, is_signed: bool, x: Pair, y: Pair) -> Pair
where
    l >= 1,
    logic l
    requires { AllExist b.old [ x.0, x.1, y.0, y.1 ] }
    ensures meaning { DividesPairs b.old b.new x y result (remainder is_signed) }
    ensures exists { GivesBoth b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if !is_signed {
        return natural_remainder(b, x, y);
    }
    let dividend = negated_by(b, x.1, x);
    let divisor = negated_by(b, y.1, y);
    let remainder = natural_remainder(b, dividend, divisor);
    negated_by(b, x.1, remainder)
}

pub fn negated_by(b: &mut Builder, sign: Value, value: Pair) -> Pair
    requires { AllExist b.old [ sign, value.0, value.1 ] }
    ensures meaning {
        Halve b.old b.new
          [ sign, value.0, value.1 ]
          result
          λ it. Long.negated_by (get_or it 0 0) (pair_at it 1)
    }
    ensures exists { GivesBoth b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    run(b, programs::negated(), &[sign, value.0, value.1])
}

fn natural_remainder<level l>(b: &mut Builder, x: Pair, y: Pair) -> Pair
where
    l >= 1,
    logic l
    requires { AllExist b.old [ x.0, x.1, y.0, y.1 ] }
    ensures meaning { DividesPairs b.old b.new x y result natural_remainder }
    ensures exists { GivesBoth b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let quotient = natural_quotient(b, x, y);
    run(
        b,
        programs::left(),
        &[x.0, x.1, y.0, y.1, quotient.0, quotient.1],
    )
}

fn natural_quotient<level l>(b: &mut Builder, x: Pair, y: Pair) -> Pair
where
    l >= 1,
    logic l
    requires { AllExist b.old [ x.0, x.1, y.0, y.1 ] }
    ensures meaning { DividesPairs b.old b.new x y result natural_quotient }
    ensures exists { GivesBoth b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let is_short = run(b, programs::short(), &[x.1, y.0, y.1]).1;
    let upper = unless(b, is_short, programs::upper(), x, y);
    let narrow = unless(b, y.1, programs::narrow(), x, (y.0, upper));
    let is_narrow = run(b, programs::is_narrow(), &[y.1]).1;
    let wide = unless(b, is_narrow, programs::wide(), x, y);
    run(b, programs::finished(), &[y.1, narrow, wide, upper])
}

/// The program's last word, or zero if the flag is set.
fn unless<level l>(b: &mut Builder, flag: Value, steps: &[Step], x: Pair, y: Pair) -> Value
where
    l >= 1,
    logic l
    requires given { IsTrue (can_run 4 steps.now) }
    requires exist { AllExist b.old [ flag, x.0, x.1, y.0, y.1 ] }
    ensures meaning {
        Carries b.old b.new [ flag, x.0, x.1, y.0, y.1 ] [ result ] λ it. [ unless steps.now it ]
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if !b.is_reached || b.at(flag).kind == Kind::Constant {
        let found = run(b, steps, &[x.0, x.1, y.0, y.1]).1;
        return run(b, programs::unless(), &[flag, found]).1;
    }
    let held = b.variable(false);
    let nothing = fold::constant(b, 0);
    b.set(held, nothing, false);

    let done = b.label();
    let zero = fold::constant(b, 0);
    b.branch(NOT_EQUAL, 8, flag, zero, done);
    let found = run(b, steps, &[x.0, x.1, y.0, y.1]).1;
    b.set(held, found, false);
    b.bind(done);
    b.get(held)
}

/// A word with the sign of a product or a quotient, from the operands' high words.
pub fn sign(b: &mut Builder, left: Value, right: Value) -> Value
    requires { AllExist b.old [ left, right ] }
    ensures meaning {
        Knows b.old b.new
          [ left, right ]
          [ result ]
          λ it. [ whole BinOp.Xor (get_or it 0 0) (get_or it 1 0) ]
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    run(b, programs::sign(), &[left, right]).1
}

pub fn run(b: &mut Builder, steps: &[Step], operands: &[Value]) -> Pair
    requires given { IsTrue (can_run (length operands.now) steps.now) }
    requires exist { AllExist b.old operands.now }
    ensures meaning { HasRun b.old b.new one_word steps.now operands.now result.0 result.1 }
    ensures exists { GivesBoth b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    steps::run(b, WORD, steps, operands)
}
