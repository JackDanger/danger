// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds a variant by subtracting, where an enum's tags count up with its variants.

ghost { from Rattle.flat.specs.Internal.Aggregates use IsCounted, Maps, MapsBelow };
ghost { from Rattle.flat.specs.Internal.Existing use GivesExisting, IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.layout.specs.Errors use to_maybe };
ghost { from Rattle.x64_backend.specs.Places use IsRunIn, run_from };
ghost { from Rattle.x64_refinement.specs.Internal.Place use IsAfter, IsPicked };
ghost { from RattleLemmas.Options use IfSome };
ghost { from std.Option use some };

use crate::builder::Builder;
use crate::fold;
use crate::fold::{arithmetic, bytes};
use flat_ir::*;
use layout::Shape;
use x64_backend::Run;

/// The run of tags that have `size` bytes, if they count up, with the bytes at which they wrap.
/// That is a whole word if they don't.
pub fn run_of(shape: &Shape, size: u8) -> Option<(Run, u8)>
    ensures {
        size ≤ 8
        → IfSome result λ it. (size ≤ it.1) × (it.1 ≤ 8) × IsRunIn shape.now (256 ^ it.1) it.0
    }
{
    let (run, bytes) = match Run::of(shape, 1 << 64) {
        Some(run) => (run, 8),
        None => (Run::of(shape, mask(size) as u128 + 1)?, size),
    };
    if is_worth_counting(shape, run) {
        Some((run, bytes))
    } else {
        None
    }
}

/// With two variants a comparison is as short, unless the tag is already the variant.
fn is_worth_counting(shape: &Shape, run: Run) -> bool {
    shape.variant_count() != 2 || (shape.untagged().is_none() && run.first == 0 && run.count == 2)
}

/// The tags wrap at `size` bytes.
pub fn count_tags<level l>(
    b: &mut Builder,
    tag: Value,
    size: u8,
    run: Run,
    untagged: Option<u32>,
) -> Value
where
    l >= 1,
    logic l
    requires { IsIndexed b.old × ValueExists b.old tag }
    ensures meaning {
        (size ≤ 8) × (run.first < 256 ^ size)
        → MapsBelow b.old b.new tag result
            (256 ^ size)
            (IsCounted (run_from run) (to_maybe untagged) (256 ^ size))
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let steps = steps_from(b, tag, size, run.first);
    match untagged {
        Some(untagged) => counted_or(b, steps, run, untagged),
        None => add(b, steps, run.lowest as u64),
    }
}

fn steps_from<level l>(b: &mut Builder, tag: Value, size: u8, first: u64) -> Value
where
    l >= 1,
    logic l
    requires { IsIndexed b.old × ValueExists b.old tag }
    ensures meaning {
        (size ≤ 8) × (first < 256 ^ size)
        → MapsBelow b.old b.new tag result
            (256 ^ size)
            λ number steps. (steps < 256 ^ size) × IsAfter (256 ^ size) first steps number
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let difference = add(b, tag, first.wrapping_neg());
    if size >= 8 {
        return difference;
    }
    keep_bits(b, difference, mask(size))
}

/// Starts from the variant with no tag, and adds the way to the counted one if that is in the run.
fn counted_or<level l>(b: &mut Builder, steps: Value, run: Run, untagged: u32) -> Value
where
    l >= 1,
    logic l
    requires { IsIndexed b.old × ValueExists b.old steps }
    ensures meaning {
        MapsBelow b.old b.new steps result (2 ^ 64) (IsPicked (run_from run) (some untagged))
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let count = fold::constant(b, run.count as u64);
    let is_inside = bytes::compare(b, BELOW, 8, steps, count);
    let way = add(b, steps, (run.lowest as u64).wrapping_sub(untagged as u64));
    let step = arithmetic::multiply(b, 8, is_inside, way);
    add(b, step, untagged as u64)
}

fn add<level l>(b: &mut Builder, value: Value, word: u64) -> Value
where
    l >= 1,
    logic l
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning { Maps b.old b.new value result λ x. (x + word) % 2 ^ 64 }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if word == 0 {
        return value;
    }

    let right = fold::constant(b, word);
    arithmetic::alu(b, ADD, 8, value, right)
}

fn keep_bits<level l>(b: &mut Builder, value: Value, word: u64) -> Value
where
    l >= 1,
    logic l
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning { Maps b.old b.new value result λ x. bit_and x word }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let right = fold::constant(b, word);
    arithmetic::alu(b, AND, 8, value, right)
}
