// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where the dialect calls `core`, a proof learns the result, and that the check passed.

#![dialect(Rust)]

#[partial]
fn gap(mut high: u128, low: u128) -> u128
    ensures { result + low ≡ high }
{
    high -= low;
    high
}

#[partial]
fn parts(value: u128, size: u128) -> (u128, u128)
    ensures { 0 < size × (result.0 ≡ value / size) × (result.1 ≡ value % size) }
{
    (value / size, value % size)
}

#[partial]
fn ratio(value: &mut i128, size: i128)
    ensures { ¬ (size ≡ pos 0) × (value.new ≡ specs.int.quotient value.old size) }
{
    *value /= size;
}

#[partial]
fn doubled(value: i128) -> i128
    ensures { result ≡ specs.int.shifted_left 128 value 1 }
{
    value << 1
}

#[partial]
fn item(items: &[u8], index: usize) -> u8
    ensures { index < length items.now }
{
    items[index]
}

fn rest(mut value: f64, size: f64) -> f64
    ensures { specs.float_operators.IsRemainder specs.floats.binary64 value size result }
{
    value %= size;
    value
}

/// This one is written in place.
fn sum(first: f32, second: f32) -> f32
    ensures { specs.float_operators.IsSum specs.floats.binary32 first second result }
{
    first + second
}

fn narrowed(value: f64) -> f32
    ensures { specs.float_operators.IsRounded specs.floats.binary32 value result }
{
    value as f32
}
