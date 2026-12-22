// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two tests of an enum agree, even if its model merges variants or forgets a field.

use core::marker::Model;

#[derive(Clone, Copy)]
pub enum Number {
    Exact(u8),
    Rounded(u8, bool),
    Missing,
}

impl Model for Number {
    ghost Value = { ℕ };
    ghost Exact = { λ n. n };
    ghost Rounded = { λ n _. n };
    ghost Missing = { 0 };
    ghost any = { 0 };
}

pub fn value(number: &Number) -> u8
    ensures { result ≡ number.now }
{
    match *number {
        Number::Rounded(n, _) if n >= 1 => n,
        Number::Rounded(..) => 0,
        Number::Exact(n) => n,
        _ => 0,
    }
}

pub fn forgotten_field(number: Number) -> bool
    ensures { result ≡ false }
{
    match number {
        Number::Rounded(_, is_up) if is_up => false,
        Number::Rounded(_, is_up) => is_up,
        _ => false,
    }
}

pub fn nested(number: Option<Number>) -> u8
    ensures { result ≡ 0 }
{
    match number {
        Some(Number::Rounded(n, _)) if n >= 1 => 0,
        Some(Number::Rounded(n, _)) => n,
        _ => 0,
    }
}

pub fn element(all: &[Number; 4], index: usize) -> u8
    requires { index < 4 }
    ensures { result ≡ 0 }
{
    match all[index] {
        Number::Rounded(n, _) if n >= 1 => 0,
        Number::Rounded(n, _) => n,
        _ => 0,
    }
}

/// Not every way past the first arm has tested the second element.
pub fn second(both: &[Number; 2]) -> u8
    ensures { result ≡ 0 }
{
    match *both {
        [Number::Missing, Number::Rounded(n, _)] if n >= 1 => 0,
        [Number::Missing, Number::Rounded(n, _)] => n,
        _ => 0,
    }
}

/// A change ends the agreement.
pub fn changed(number: &mut Number) -> u8
    ensures { result ≡ number.new }
{
    if let Number::Rounded(n, _) = number {
        *n = 7;
    }
    match *number {
        Number::Exact(n) | Number::Rounded(n, _) => n,
        Number::Missing => 0,
    }
}

#[derive(Clone, Copy)]
pub enum Coin {
    Penny,
    Nickel,
    Dime,
    OldDime,
    Quarter,
}

impl Model for Coin {
    ghost Value = { ℕ };
    ghost Penny = { 1 };
    ghost Nickel = { 5 };
    ghost Dime = { 10 };
    ghost OldDime = { 10 };
    ghost Quarter = { 25 };
    ghost any = { 1 };
}

/// The second default says only which position it isn't.
pub fn is_silver(coin: Coin) -> bool
    ensures { result ≡ true → 10 ≤ coin }
{
    !matches!(coin, Coin::Penny) && !matches!(coin, Coin::Nickel)
}

/// Only one way to the second test has had the first.
pub fn is_over_a_cent(coin: Coin, checks_nickel: bool) -> bool
    ensures { result ≡ true → 5 ≤ coin }
{
    if checks_nickel && matches!(coin, Coin::Nickel) {
        return true;
    }
    !matches!(coin, Coin::Penny)
}
