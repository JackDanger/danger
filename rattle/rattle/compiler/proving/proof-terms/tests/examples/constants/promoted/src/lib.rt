// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Goals see a promoted value as a literal.

#![total]

#[derive(Clone, Copy)]
pub struct Point {
    x: u8,
    y: isize,
}

#[derive(Clone, Copy)]
pub struct Meters(f64);

fn get(it: &'static u8) -> u8
    ensures { result ≡ it.now }
{
    *it
}

pub fn eight() -> u8
    ensures { result ≡ 8 }
{
    get(&7) + 1
}

pub fn three() -> &'static [u8]
    ensures { length result.now ≡ 3 }
{
    &[1, 2, 3]
}

pub fn point() -> &'static Point
    ensures { result.now.x ≡ 3 }
{
    &Point { x: 3, y: -4 }
}

pub fn data() -> &'static (Option<Meters>, [&'static str; 2], &'static [u8], [u8; 0]) {
    &(Some(Meters(0.5)), ["é", ""], b"x", [])
}

pub fn scalars() -> &'static (i8, (u128, i128, i128), char, bool, (), usize) {
    &(-1, (u128::MAX, i128::MIN, 1), 'é', true, (), 9)
}

pub fn second() -> u64
    ensures { result ≡ 1 }
{
    const { core::time::Duration::from_secs(1) }.as_secs()
}
