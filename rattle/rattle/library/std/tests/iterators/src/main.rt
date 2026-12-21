// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Claims that rest on what the library's iterators yield.

use std::iter::{once, successors};

#[total]
fn sum(numbers: &[u32]) -> u32
    requires { specs.sum numbers.now < 2 ^ 32 }
    ensures { result ≡ specs.sum numbers.now }
{
    let mut total = 0;
    for number in numbers {
        total += *number;
    }
    total
}

fn halves(numbers: &[u8]) -> Vec<u8>
    ensures { result ≡ specs.map (λ n. n / 2) numbers.now }
{
    numbers.iter().map(|n| -> u8 ensures { result ≡ n.now / 2 } { *n / 2 }).collect()
}

fn backwards(numbers: &Vec<u8>) -> Vec<u8>
    ensures { specs.reverse result ≡ numbers.now }
{
    numbers.iter().copied().rev().collect()
}

fn up_to(end: u8) -> Vec<u8>
    ensures { result ≡ specs.count_from 0 end }
{
    (0..end).collect()
}

fn paired<'a>(left: &'a [u8], right: &'a [bool]) -> Vec<(&'a u8, &'a bool)>
    ensures { specs.map (λ it. (it.0.now, it.1.now)) result ≡ specs.zip left.now right.now }
{
    left.iter().zip(right).collect()
}

fn numbered(numbers: &[u8]) -> Vec<(usize, &u8)>
    requires { length numbers.now ≤ 2 ^ 32 }
    ensures indices { specs.map (λ it. it.0) result ≡ specs.count_from 0 (length numbers.now) }
    ensures items { specs.map (λ it. it.1.now) result ≡ numbers.now }
{
    numbers.iter().enumerate().collect()
}

#[total]
fn clear(numbers: &mut [u8])
    ensures { numbers.new ≡ specs.map (λ _. 0) numbers.old }
{
    for number in numbers {
        *number = 0;
    }
}

fn clear_first(numbers: &mut [u8])
    ensures { drop 1 numbers.new ≡ drop 1 numbers.old }
{
    if let Some(first) = numbers.iter_mut().next() {
        *first = 0;
    }
}

#[total]
fn last_through(end: u8) -> u8
    ensures { result ≡ end }
{
    let mut last = 0;
    for number in 0..=end {
        last = number;
    }
    last
}

fn moved(numbers: Vec<u8>) -> Vec<u8>
    ensures { result ≡ numbers }
{
    numbers.into_iter().collect()
}

#[total]
fn at_most_three(numbers: &[u8]) -> u8
    ensures { result ≤ 3 }
{
    let mut turns = 0;
    for _number in numbers.iter().take(3) {
        turns += 1;
    }
    turns
}

fn peeked(numbers: &[u8]) -> (Option<u8>, Option<u8>)
    ensures { result.0 ≡ result.1 }
{
    let mut rest = numbers.iter().copied().peekable();
    let ahead = rest.peek().copied();
    (ahead, rest.next())
}

fn first_or(numbers: &[u8], other: u8) -> Option<u8>
    ensures { Some result ≡ specs.get_elem? (specs.map Some (numbers.now ++ [ other ])) 0 }
{
    numbers.iter().copied().chain(once(other)).next()
}

fn doubled(start: u8) -> Option<u8>
    requires { start < 128 }
    ensures { result ≡ Some (2 * start) }
{
    let twice = |n: &u8| -> Option<u8> ensures { n.now < 128 → result ≡ Some (2 * n.now) } {
        if *n < 128 { Some(2 * *n) } else { None }
    };
    let mut powers = successors(Some(start), twice);
    powers.next();
    powers.next()
}

fn an_odd_one(numbers: &[u8]) -> Option<&u8>
    ensures { elim result [ Some n ↦ n.now % 2 ≡ 1 | None ↦ ⊤ ] }
{
    numbers.iter().filter(|n| -> bool ensures { result ≡ eqb (n.now.now % 2) 1 } { **n % 2 == 1 }).next()
}

fn counted(numbers: &[u8]) -> usize
    requires { length numbers.now < 2 ^ 32 }
    ensures { result ≡ length numbers.now }
{
    numbers.iter().count()
}

fn are_small(numbers: &[u8]) -> bool
    ensures { result ≡ specs.are_small numbers.now }
{
    numbers.iter().all(|n| -> bool ensures { result ≡ ltb n.now 10 } { *n < 10 })
}

fn folded(numbers: &[u32]) -> u32
    requires { specs.sum numbers.now < 2 ^ 32 }
    ensures { result ≡ specs.sum numbers.now }
{
    let add = |sum: u32, n: &u32| -> u32 ensures { sum + n.now < 2 ^ 32 → result ≡ sum + n.now } {
        if *n <= !0 - sum { sum + *n } else { 0 }
    };
    numbers.iter().fold(0, add)
}

fn main() -> u8
    ensures { result ≡ 42 }
{
    let halved = halves(&[4, 6]);
    sum(&[30, 7]) as u8 + halved[0] + halved[1]
}
