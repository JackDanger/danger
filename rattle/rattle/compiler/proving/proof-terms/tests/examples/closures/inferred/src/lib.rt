// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure with no clauses requires what its body needs, and ensures what its body does.

use core::array::from_fn;

pub fn xor(left: [u8; 4], right: [u8; 4]) -> [u8; 4] {
    from_fn(|index| left[index] ^ right[index])
}

pub fn successor(digit: u8) -> u8
    requires { digit < 10 }
    ensures { result ≡ digit + 1 }
{
    Some(digit).map(|number| number + 1).unwrap_or(0)
}

pub fn element<T, const N: usize>(all: &[T; N], index: usize) -> Option<&T>
    requires { index < N }
{
    Some(index).map(|index| &all[index])
}

/// Its answer uses that each call keeps `numbers`.
pub fn are_digits(numbers: &[u8]) -> bool {
    (0..numbers.len()).all(move |index| numbers[index] < 10)
}

pub fn twice(step: u8) -> u8
    requires { step < 100 }
    ensures { result ≡ step + step }
{
    let mut total = 0u8;
    let mut add = || total += step;
    add();
    add();
    total
}

pub fn with_two_returns(parts: u8) -> u8
    ensures { result ≤ 100 }
{
    let share = |whole: u8| {
        if parts == 0 {
            return 0;
        }
        whole - whole / 2
    };
    share(100)
}

/// It is an `Fn`, and is called through its `FnOnce`.
pub fn by_a_weaker_trait() -> u8
    ensures { result ≡ 8 }
{
    let double = |number: u8| number * 2;
    Some(double(2)).map(double).unwrap_or(0)
}

pub fn nested() -> u8
    ensures { result ≡ 3 }
{
    let next = |number: u8| number + 1;
    let second = |number: u8| Some(next(number)).map(|it| it + 1).unwrap_or(0);
    second(1)
}

#[total]
pub fn without_a_panic() -> Option<u8> {
    Some(Some(1u8)).map(|inner| inner.unwrap())
}

pub fn with_only_a_requires() -> u8
    ensures { result ≡ 5 }
{
    let next = |number: u8| -> u8
        requires { number < 10 }
    { number + 1 };
    next(4)
}

fn apply<F: FnOnce(u8) -> u8 + Unconditional>(f: F, number: u8) -> u8
    ensures { F-FnOnce.post f number result }
{
    f(number)
}

/// Its goal stays inside it.
pub fn unconditional() -> u8
    ensures { result ≡ 6 }
{
    apply(|number| number / 2 + 1, 10)
}

/// So does this one's, since it leaves its function.
pub fn returned() -> impl Fn(u8) -> u8 + Unconditional + Drop {
    |number| number / 2 + 1
}

/// With a `prove!` too.
pub fn with_a_claim() -> u8 {
    let half = |number: u8| {
        let half = number / 2;
        prove! { half < 128 };
        half + 1
    };
    half(3)
}

/// The loop has no invariant, so the closure says little of its result.
pub fn with_a_loop(all: [u8; 4]) -> u8 {
    let repeat = |index: usize| {
        let mut mixed = 0;
        for _ in 0..3u8 {
            mixed ^= all[index];
        }
        mixed
    };
    repeat(3)
}

/// Each `⊤` keeps that half from being inferred.
pub fn opted_out(kept: u8) -> Option<u8> {
    let half = |number: u8| -> u8
        requires { ⊤ }
    { number / 2 + 1 };
    let same = |number: u8| -> u8
        ensures { ⊤ }
    { number };
    let mut last = 0;
    let mut note = |number: u8| -> u8
        ensures { ⊤ }
    {
        last = number;
        kept
    };
    Some(note(same(half(255)))).map(
        |number: u8| -> u8
            ensures { ⊤ }
        { number },
    )
}

fn hide<F: Fn(u8) -> u8 + Drop>(step: F, number: u8) -> impl Fn(u8) -> u8 + Drop
    requires { F-Fn.pre step number }
    ensures { result-Fn.pre result number }
{
    step
}

pub fn hidden() -> u8 {
    let next = hide(|number: u8| number + 1, 254);
    next(254)
}

/// A `post` has a string's bytes.
pub fn spelled_length(is_on: bool) -> usize
    ensures { result < 4 }
{
    let spell = |is_on: bool| if is_on { "on" } else { "off" };
    spell(is_on).len()
}

pub fn counted_bytes() -> usize
    ensures { result ≡ 4 }
{
    let count = || {
        let magic: &[u8] = b"\x7fELF";
        magic.len()
    };
    count()
}
