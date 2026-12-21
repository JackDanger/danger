// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From a float's bits to two words. It drops the fraction and stops at the ends of the range,
//! which also serves the casts that are only defined within it.

ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Operating.Halves.Division use AllExist, GivesBoth, Halve, pair_at
};
ghost { use Rattle.o3_words.specs.Long };
ghost { from native.List use get_or };

use super::programs;
use crate::builder::Builder;
use crate::scalars::long::division::{Pair, negated_by, run};
use flat_ir::*;
use machine::Float;

pub fn clamped(b: &mut Builder, is_signed: bool, format: Float, bits: Value) -> Pair
    requires { AllExist b.old [ bits ] }
    ensures meaning {
        Halve b.old b.new [ bits ] result λ it. Long.from_float is_signed format (get_or it 0 0)
    }
    ensures exists { GivesBoth b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let (sign, rest) = run(b, &programs::raised(format), &[bits]);
    let size = whole_part(b, format, rest);
    let (low, high) = with_sign(b, is_signed, sign, size);
    run(b, &programs::unless_nan(format), &[rest, low, high])
}

/// The magnitude, up to the greatest number of 128 bits. The exponent is at the top of `rest`.
fn whole_part(b: &mut Builder, format: Float, rest: Value) -> Pair
    requires { AllExist b.old [ rest ] }
    ensures meaning {
        Halve b.old b.new [ rest ] result λ it. Long.whole_part format (get_or it 0 0)
    }
    ensures exists { GivesBoth b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let (exponent, places) = run(b, &programs::exponent(format), &[rest]);
    let (zero, digits) = run(b, &programs::digits(format), &[rest]);
    let (low, high) = run(b, programs::to_right(), &[zero, digits, places]);
    run(b, &programs::capped(format), &[low, high, exponent])
}

fn with_sign(b: &mut Builder, is_signed: bool, sign: Value, size: Pair) -> Pair
    requires { AllExist b.old [ sign, size.0, size.1 ] }
    ensures meaning {
        Halve b.old b.new
          [ sign, size.0, size.1 ]
          result
          λ it. Long.with_sign is_signed (get_or it 0 0) (pair_at it 1)
    }
    ensures exists { GivesBoth b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if !is_signed {
        return run(b, programs::unless_negative(), &[sign, size.0, size.1]);
    }
    let (low, high) = negated_by(b, sign, size);
    run(b, programs::unless_large(), &[sign, size.1, low, high])
}
