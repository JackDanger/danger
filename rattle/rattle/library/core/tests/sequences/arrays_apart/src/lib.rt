// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pattern that moves elements out of an array leaves no goal of its own, and keeps their values.
#![total]

pub fn both<T>(items: [T; 2]) -> (T, T)
    ensures { items ≡ result.0 ∷ result.1 ∷ [] }
{
    let [first, second] = items;
    (first, second)
}

pub fn ends<T>(items: [T; 1000]) -> (T, [T; 998], T)
    ensures { items ≡ result.0 ∷ (result.1 ++ (result.2 ∷ [])) }
{
    let [first, middle @ .., last] = items;
    (first, middle, last)
}

#[derive(Drop)]
pub struct Token(u8);

pub fn skipping(items: [Token; 5]) -> Token {
    let [_, _, third, ..] = items;
    third
}

pub fn leaving(items: [Option<Token>; 2]) -> Option<Token> {
    let [first, Some(second)] = items else {
        return None;
    };
    if second.0 == 0 { first } else { Some(second) }
}
