// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tactic answers each goal that `proofs/` doesn't.

fn average(a: u8, b: u8) -> u8
    ensures { result * 2 ≤ a + b }
{
    ((a as u16 + b as u16) / 2) as u8
}

fn distance(a: i8, b: i8) -> i16 {
    if a < b { b as i16 - a as i16 } else { a as i16 - b as i16 }
}

fn after_the_first(all: &[u8]) -> u8 {
    if all.len() < 2 { 0 } else { all.split_at(1).1[0] }
}

fn low_byte(value: u32) -> u8 {
    (value & 0xff) as u8
}

fn total(all: &[u8; 4]) -> u8 {
    let (mut index, mut sum) = (0, 0);
    while index < 4 {
        sum ^= all[index];
        index += 1;
    }
    sum
}

fn second<T: Drop>(first: T, second: T) -> T
    ensures { result ≡ second }
{
    second
}

fn below(count: u8) -> u8
    ghost limit: { ℕ }
    requires { count < limit }
    ensures { result < limit }
{
    count / 2
}

fn in_a_closure() -> u8 {
    let next = |count: u8| if count < 9 { count + 1 } else { 0 };
    next(1)
}

macro_rules! halving {
    ($name:ident, $ty:ty) => {
        fn $name(count: $ty) -> $ty {
            count / 2 + 1
        }
    };
}

halving!(from_a_macro, u16);

async fn later(count: u8) -> u8 {
    count / 2 + 1
}

async fn much_later() -> u8 {
    later(1).await / 2 + 1
}

fn boxed(count: Box<u8>) -> u8 {
    *count / 2 + 1
}

/// `proofs/Doubling.antt` answers what it returns, and the tactic that it doesn't overflow.
fn double(count: u8) -> u8
    requires { count < 128 }
    ensures { result ≡ specs.twice count }
{
    count + count
}

fn double_by_lemma(count: u8) -> u8
    requires { count < 128 }
    ensures { result ≡ specs.twice count }
{
    count * 2
}

/// An answer to one goal can be in `proofs/Lib.antt` too.
fn next(count: u8) -> u8
    requires { count < 9 }
{
    count + 1
}

/// An answer to all of a function's goals leaves the tactic none.
fn previous(count: u8) -> u8
    requires { 0 < count }
{
    count - 1
}

/// `proofs/Lib.antt` needn't export such an answer, if its module is public.
fn two_less(count: u8) -> u8
    requires { 1 < count }
{
    count - 2
}

/// A tactic reads `a > b` as `b < a`, and `≥` likewise.
fn gap(high: u8, low: u8) -> u8
    requires { high > low }
    ensures { (result ≥ 1) × (high + 1 > result) }
{
    high - low
}

fn signed_gap(high: i8, low: i8) -> i8
    requires { (high >ℤ low) × (low ≥ℤ pos 0) }
    ensures { (result ≥ℤ pos 1) × (high ≥ℤ result) }
{
    high - low
}
