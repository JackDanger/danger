// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An enum's cast reads its tag. Goals know what they would after a `match`.

#[derive(Clone, Copy)]
pub enum Suit {
    Clubs,
    Diamonds,
    Hearts,
}

#[derive(Clone, Copy)]
#[repr(u8)]
pub enum Top {
    Nearly = 254,
    Quite,
}

#[derive(Clone, Copy)]
#[repr(i8)]
pub enum Slope {
    Down = -1,
    Flat,
    Up,
}

#[derive(Clone, Copy)]
pub enum Month {
    January = 1,
    February,
}

#[derive(Clone, Copy)]
#[repr(usize)]
pub enum Word {
    Third = 2,
    Fourth,
}

#[total]
pub fn number(suit: Suit) -> u8
    ensures { result < 3 }
{
    suit as u8
}

#[total]
pub fn score(suit: Suit, scores: &[u8; 3]) -> u8 {
    scores[suit as usize]
}

#[total]
pub fn top(it: Top) -> u8
    ensures { 254 ≤ result }
{
    it as u8
}

#[total]
pub fn rise(slope: &Slope) -> i8 {
    let step = *slope as i8;
    step + 126
}

#[total]
pub fn sum(month: Month, word: Word) -> u32 {
    month as u32 + word as u32
}
