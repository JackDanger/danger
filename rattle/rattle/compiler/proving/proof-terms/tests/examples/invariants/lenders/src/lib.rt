// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A reference goes out of scope while fields are lent from under an invariant. That is asked once they are back.

#[derive(Drop)]
struct Range {
    low: u8,
    high: u8,
    uses: u8,
    ghost is_ordered: { low ≤ high },
}

#[derive(Drop)]
struct Dial {
    range: Range,
    spare: u8,
}

fn range_of(dial: &mut Dial) -> Option<&mut Range> {
    Some(&mut dial.range)
}

fn destructure(dial: &mut Dial)
    ensures { dial.new.range.high ≡ 9 }
{
    let Range { low, high, .. } = &mut dial.range;
    *low = 5;
    *high = 9;
}

fn both(one: &mut Dial, other: &mut Dial) {
    let (Range { low, .. }, Range { high, .. }) = (&mut one.range, &mut other.range);
    *low = 0;
    *high = 255;
}

fn in_a_box(range: &mut Box<Range>) {
    let low = &mut range.low;
    *low = 0;
}

fn after_a_call(dial: &mut Dial, limit: u8) {
    let Some(Range { low, high, .. }) = range_of(dial) else {
        return;
    };
    while *low < limit {
        *low += 1;
    }
    *high = *low;
}

fn from_a_block(dial: &mut Dial, is_wide: bool) {
    let low = {
        let range = &mut dial.range;
        &mut range.low
    };
    if is_wide {
        *low = 0;
    }
}

/// The loan reaches the caller on one path, where any last value has to do.
fn counter(dial: &mut Dial) -> &mut u8 {
    let Range { uses, .. } = &mut dial.range;
    if *uses == 0 {
        *uses = 1;
        return uses;
    }
    dial.range.uses = 0;
    &mut dial.spare
}
