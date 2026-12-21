// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What clauses call the members of an `impl Trait`.

pub trait Score {
    ghost value: { Self → ℕ };

    fn score(&self) -> u8
        ensures { result ≡ value self.now };
}

#[derive(Clone, Copy)]
struct Card {
    rank: u8,
}

impl Score for Card {
    ghost value = { λ it. it.rank };

    fn score(&self) -> u8 {
        self.rank
    }
}

impl Score for (u64, u8) {
    ghost value = { λ it. it.1 };

    fn score(&self) -> u8 {
        self.1
    }
}

pub fn left_score(left: &impl Score, _right: &impl Score) -> u8
    ensures { result ≡ impl-Score-Score.value left.now }
{
    left.score()
}

pub fn always(value: u8) -> impl Fn() -> u8 + Drop {
    move || value
}

/// This is all that a caller's proof needs of the result.
pub fn worth(rank: u8) -> impl Score + Drop
    ensures { result-Score.value result ≡ rank }
{
    Card { rank }
}

/// None of its methods mentions `Self`.
pub trait Suit {
    type Rank;

    ghost size: { ℕ };

    fn count() -> u8
        ensures { result ≡ size };

    fn has(rank: Self::Rank) -> bool;
}

impl Suit for Card {
    type Rank = u8;

    ghost size = { 13 };

    fn count() -> u8 {
        13
    }

    fn has(rank: u8) -> bool {
        rank < 13
    }
}

pub fn any_suit() -> impl Suit<Rank = u8> + Drop
    ensures { result-Suit.size ≡ 13 }
{
    Card { rank: 0 }
}

pub fn count_in<T: Suit>(_suit: &T) -> u8
    ensures { result ≡ T-Suit.size }
{
    T::count()
}
