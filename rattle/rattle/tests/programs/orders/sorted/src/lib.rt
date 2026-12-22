// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A sorted pair, which is proved once for any order.

#[derive(Clone, Copy)]
pub struct Point {
    pub x: u8,
    pub y: u8,
}

pub trait Key {
    ghost key_of: { Self → ℕ };

    fn key(&self) -> u8
        ensures { result ≡ key_of self.now };
}

/// By default, no point comes before another.
impl Key for Point {
    ghost key_of = { λ _. 0 };

    fn key(&self) -> u8 {
        0
    }
}

/// The impl is part of its type.
#[derive(Clone, Copy)]
#[keyed_by(Key)]
pub struct Pair<T: Key> {
    pub low: T,
    pub high: T,
}

impl<T: Key> Pair<T> {
    pub fn new(a: T, b: T) -> Self
        ensures {
            (T-Key.key_of a ≤ T-Key.key_of b → (result.low ≡ a) × (result.high ≡ b))
            × (T-Key.key_of b < T-Key.key_of a → (result.low ≡ b) × (result.high ≡ a))
        }
    {
        if a.key() <= b.key() {
            Pair { low: a, high: b }
        } else {
            Pair { low: b, high: a }
        }
    }

    pub fn gap(&self) -> u8
        requires { T-Key.key_of self.now.low ≤ T-Key.key_of self.now.high }
        ensures { T-Key.key_of self.now.low + result ≡ T-Key.key_of self.now.high }
    {
        self.high.key() - self.low.key()
    }
}
