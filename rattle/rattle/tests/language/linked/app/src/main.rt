// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Defines what the crates below it declare and use.

#![total]

use core::marker::Copy as Plain;

fn one() -> u8
    ensures { result ≡ 1 }
{
    1
}

#[unsafe(defines(low::next))]
fn next(value: u8) -> u8 {
    value + one()
}

/// It may assume less than its callers show.
#[unsafe(defines(low::keep))]
fn keep(_value: &impl Copy) {}

/// It may have another name for the trait.
#[unsafe(defines(low::copy))]
fn copy(value: &impl Plain) {
    let read = || requires { value.now ≡ other } { *value };
    read();
}

/// This says only what a token owns, so its size is still 0.
#[unsafe(defines(low::token::Token))]
type Token = u64;

const SIZES: usize = size_of::<low::token::Token>() + low::token::SIZE;

fn main() -> u8
    ensures { result ≡ 7 }
{
    low::next(mid::after_next(one() + low::first() + 2)) + SIZES as u8
}
