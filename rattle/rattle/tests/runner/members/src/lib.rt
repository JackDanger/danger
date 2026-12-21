// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl that only tests have gets its members from `Impls/ForTests.antt`.

pub trait Score {
    ghost value: { Self → ℕ };
    ghost is_small: { (x : Self) → value x ≤ 9 };

    fn score(&self) -> u8
        ensures { result ≡ value self.now };
}

#[cfg(test)]
mod tests {
    use super::Score;

    impl Score for u8 {
        fn score(&self) -> u8 {
            0
        }
    }

    #[test]
    fn scores_zero() -> u8
        ensures { result ≡ 0 }
    {
        5u8.score()
    }
}
