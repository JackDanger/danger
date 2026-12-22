// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The dialect's operators call the traits, so a proof learns their results.

#![dialect(Rust)]

fn mean(first: u8, second: u8) -> u8
    requires { first < 100 × second < 100 }
    ensures { result ≡ (first + second) / 2 }
{
    (first + second) / 2
}

#[partial]
fn after(index: usize) -> usize
    ensures { index < result }
{
    index + 1
}

fn scaled(value: i128, places: u32) -> (i128, u64)
    requires { pos 0 ≤ℤ value × places ≡ 4 }
    ensures { result ≡ (pos 0 -ℤ value, 16) }
{
    (-value, 1 << places)
}

fn area(width: u128, height: u128) -> u128
    requires { width < 10 × height < 10 }
    ensures { result ≡ width * height }
{
    let mut area = width;
    area *= height;
    area
}

fn percent(value: u16) -> u16
    ensures { result ≤ 100 }
{
    value.clamp(0, 100)
}
