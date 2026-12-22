// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A static is read once for its crate, and its invariants are one goal.

#![total]

use tables::{DIGITS, Digit, WORDS};

#[derive(Clone, Copy)]
pub struct Even {
    pub value: u8,
    ghost is_even: { value % 2 ≡ 0 },
}

#[derive(Clone, Copy)]
pub enum Gap {
    Closed,
    Narrow { width: u8, ghost is_narrow: { width < 4 } },
    Wide { width: u8, ghost is_wide: { 4 ≤ width } },
}

static TWO: Even = Even { value: 2 };
static FOUR: Even = Even { value: 4 };

/// `proofs/` answers its goal.
static EVENS: [&Even; 3] = [&FOUR, &TWO, &FOUR];

/// A tactic answers this one, for each value in turn.
static GAPS: [(Gap, Even, &str); 4] = [
    (Gap::Wide { width: 9 }, Even { value: 0 }, "wide"),
    (Gap::Closed, Even { value: 6 }, "closed"),
    (Gap::Narrow { width: 1 }, Even { value: 0 }, "narrow"),
    (Gap::Wide { width: 4 }, Even { value: 8 }, "wide"),
];

const ROWS: &[&[&str]] = &[&["a", "b"], &[], &["c"]];

pub fn first_even() -> u8
    ensures { result ≡ 4 }
{
    EVENS[0].value
}

/// It reaches `TWO` first, so its uses aren't in the order that `EVENS` has them.
pub fn after_two() -> (u8, u8) {
    (TWO.value, EVENS[2].value)
}

pub fn gaps() -> (Gap, Gap) {
    (GAPS[0].0, GAPS[1].0)
}

pub fn for_any<T: Copy>(it: T) -> (T, Even) {
    (it, GAPS[3].1)
}

pub async fn later() -> &'static str {
    GAPS[2].2
}

/// The closure's contract is read off its body, so it shares nothing.
pub fn in_a_closure() -> Even {
    let read = || GAPS[1].1;
    read()
}

pub fn row_count() -> usize
    ensures { result ≡ 3 }
{
    ROWS.len()
}

pub fn first_row() -> &'static [&'static str] {
    ROWS[0]
}

pub fn of_another_crate() -> (Digit, Digit, &'static str) {
    (DIGITS[0], last_digit(), WORDS[0].0)
}

fn last_digit() -> Digit {
    DIGITS[2]
}

pub struct Fork {
    pub left: &'static [Fork],
    pub right: Option<&'static [Fork; 2]>,
    pub weight: u8,
}

const LEAF: Fork = Fork {
    left: &[],
    right: None,
    weight: 0,
};

static LEAVES: [Fork; 2] = [LEAF; 2];

macro_rules! levels {
    ($($above:ident on $below:ident),*) => {
        $(static $above: [Fork; 2] = [
            Fork { left: &$below, right: Some(&$below), weight: 1 },
            Fork { left: &$below, right: None, weight: 2 },
        ];)*
    };
}

levels!(A on LEAVES, B on A, C on B, D on C, E on D, F on E, G on F, H on G, I on H, J on I);
levels!(K on J, L on K, M on L, N on M, O on N, P on O, Q on P, R on Q, S on R, TOP on S);

/// Billions of paths lead to `LEAVES`, which is read once.
pub fn top() -> &'static [Fork; 2] {
    &TOP
}
