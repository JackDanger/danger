// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tuple's `.N` means the same in a clause as in code.

#![total]

pub fn last(t: (u8, (u8, u8), u8)) -> u8
    ensures { result ≡ t.2 }
{
    t.2
}

pub fn inner(t: (u8, (u8, u8), u8)) -> u8
    ensures { result ≡ t.1.1 }
{
    t.1.1
}

pub fn rotate<T>(t: (T, T, T, T)) -> (T, T, T, T)
    ensures { result ≡ (t.1, t.2, t.3, t.0) }
{
    let (a, b, c, d) = t;
    (b, c, d, a)
}

pub fn set_middle(t: &mut (u8, u8, u8))
    ensures { t.new ≡ (t.old.0, 7, t.old.2) }
{
    t.1 = 7;
}

pub fn write_through(t: (u8, &mut u8, bool))
    ensures { t.1.new ≡ t.0 }
{
    *t.1 = t.0;
}

pub struct Point {
    pub at: (u8, u8, u8),
}

pub fn height(point: &Point) -> u8
    ensures { result ≡ point.now.at.2 }
{
    point.at.2
}

pub fn twelfth(t: (u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8)) -> u8
    ensures { result ≡ t.11 }
{
    t.11
}

pub fn by_closure(n: u8) -> u8
    ensures { result ≡ n }
{
    let second = |_a: u8, b: u8, _c: u8| -> u8 ensures { result ≡ b } { b };
    second(0, n, 1)
}

#[partial]
pub fn by_pointer(pick: fn(u8, u8, u8) -> u8, n: u8) -> u8
    requires can_call { (given : ℕ × ℕ × ℕ) → pick-fn.pre pick given }
    requires picks { (given : ℕ × ℕ × ℕ) (it : ℕ) → pick-fn.post pick given it → it ≡ given.1 }
    ensures { result ≡ n }
{
    pick(0, n, 1)
}

/// A tuple that is too long to be flat still has proofs.
pub fn clear_thirteenth(t: &mut (u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8)) {
    t.12 = 0;
}

#[derive(Drop)]
pub struct Token {}

pub trait Holds {
    type Held: Drop;
}

impl Holds for Token {
    type Held = (Token, u8, u8);
}

fn drop_twelve<T: Drop>(_all: (T, T, T, T, T, T, T, T, T, T, T, u8)) {}
