// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A field is lent to the caller from under an invariant, which may rest on the field's own.

#[derive(Drop)]
struct Digit {
    value: u8,
    ghost is_small: { value < 10 },
}

#[derive(Drop)]
struct Pair {
    first: Digit,
    second: Digit,
    extra: u16,
    ghost fits: { first.value + second.value + extra < 100 × extra < 80 },
}

#[derive(Drop)]
struct Row {
    pair: Pair,
    limit: u16,
    ghost is_under: { pair.extra < limit × 80 ≤ limit },
}

fn first(pair: &mut Pair) -> &mut Digit {
    &mut pair.first
}

fn both(pair: &mut Pair) -> (&mut Digit, &mut Digit) {
    (&mut pair.first, &mut pair.second)
}

fn after_a_write(pair: &mut Pair) -> &mut Digit
    ensures { pair.new.extra ≡ 0 }
{
    pair.extra = 0;
    &mut pair.second
}

fn whole(row: &mut Row) -> &mut Pair {
    &mut row.pair
}

fn nested(row: &mut Row) -> &mut Digit {
    &mut row.pair.first
}

fn on_one_path(pair: &mut Pair, other: &mut Digit, is_first: bool) -> u8 {
    let chosen = if is_first { first(pair) } else { other };
    chosen.value = 9;
    pair.first.value
}

fn either(pair: &mut Pair, is_first: bool) -> &mut Digit {
    if is_first {
        return &mut pair.first;
    }
    pair.extra = 1;
    &mut pair.second
}

fn leaked(pair: &mut Pair) -> u16
    ensures { result < 80 }
{
    std::mem::forget(first(pair));
    pair.extra
}
