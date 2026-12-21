// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Impls with no ghost lines. `specs/Impls.antt` gives their functions, and `proofs/Impls.antt` their laws.

use core::cmp::Ordering;

#[derive(Clone, Copy)]
struct Job {
    cost: u32,
    name: u8,
}

impl PartialEq for Job {
    fn eq(&self, other: &Self) -> bool {
        self.cost.eq(&other.cost)
    }
}

impl Eq for Job {}

impl PartialOrd for Job {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Job {
    fn cmp(&self, other: &Self) -> Ordering {
        self.cost.cmp(&other.cost)
    }
}

trait Score {
    ghost value: { Self → ℕ };
    ghost is_small: { (x : Self) → value x ≤ 9 };

    fn score(&self) -> u8
        ensures { result ≡ value self.now };
}

impl Score for Job {
    fn score(&self) -> u8 {
        7
    }
}

impl<T: Score> Score for (T, u8) {
    fn score(&self) -> u8 {
        self.0.score()
    }
}

fn main() -> u8
    ensures { result ≡ 7 }
{
    let (one, other) = (Job { cost: 1, name: 2 }, Job { cost: 2, name: 1 });
    (one.max(other), 0u8).score()
}
