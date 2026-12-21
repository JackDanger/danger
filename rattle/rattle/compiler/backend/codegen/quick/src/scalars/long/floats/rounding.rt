// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From two words to a float's bits. The top 63 bits are converted, with the lowest set if any bit
//! below them is, so that they round as the whole number does. Then the exponent is raised.

ghost { from Rattle.flat.specs.Internal.Existing use GivesExisting };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Operating.Halves.Division use AllExist, pair_at };
ghost { from Rattle.flat.specs.Internal.Operating.Programs use Knows };
ghost { from Rattle.machine.types use Size };
ghost { from Rattle.o3_tracking.specs.Floats use signed_to_float };
ghost { use Rattle.o3_words.specs.Long };
ghost { from native.List use get_or };

use super::{bytes_of, programs};
use crate::builder::Builder;
use crate::fold::bytes::to_word;
use crate::scalars::floats::signed_to_float;
use crate::scalars::long::division::{Pair, negated_by, run};
use flat_ir::*;
use machine::Float;

pub fn nearest(b: &mut Builder, is_signed: bool, format: Float, x: Pair) -> Value
    requires { AllExist b.old [ x.0, x.1 ] }
    ensures meaning {
        Knows b.old b.new
          [ x.0, x.1 ]
          [ result ]
          λ it. [ (Long.to_float is_signed format (pair_at it 0)).low ]
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if !is_signed {
        let excess = run(b, programs::excess(), &[x.0, x.1]).1;
        let odd = to_odd(b, x, excess);
        return scaled(b, format, odd, excess);
    }
    let size = negated_by(b, x.1, x);
    let excess = run(b, programs::excess(), &[size.0, size.1]).1;
    let odd = to_odd(b, size, excess);
    let short = run(b, programs::negated(), &[x.1, odd]).1;
    scaled(b, format, short, excess)
}

fn to_odd(b: &mut Builder, x: Pair, excess: Value) -> Value
    requires { AllExist b.old [ x.0, x.1, excess ] }
    ensures meaning {
        Knows b.old b.new
          [ x.0, x.1, excess ]
          [ result ]
          λ it. [ Long.to_odd (pair_at it 0) (get_or it 2 0) ]
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let kept = run(b, programs::to_right(), &[x.0, x.1, excess]);
    let back = run(b, programs::to_left(), &[kept.0, kept.1, excess]);
    run(b, programs::marked(), &[kept.0, back.0, back.1, x.0, x.1]).1
}

fn scaled(b: &mut Builder, format: Float, short: Value, excess: Value) -> Value
    requires { AllExist b.old [ short, excess ] }
    ensures meaning {
        Knows b.old b.new
          [ short, excess ]
          [ result ]
          λ it. [ Long.scaled format (get_or it 0 0) (get_or it 1 0) ]
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let bits = converted(b, format, short);
    run(b, &programs::scaled(format), &[bits, excess]).1
}

/// The bits of the float that is nearest to a signed word.
fn converted(b: &mut Builder, format: Float, word: Value) -> Value
    requires { AllExist b.old [ word ] }
    ensures meaning {
        Knows b.old b.new
          [ word ]
          [ result ]
          λ it. [ signed_to_float format Size.S64 (get_or it 0 0) ]
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let width = bytes_of(format);
    let float = signed_to_float(b, width, word);
    to_word(b, float, width)
}
