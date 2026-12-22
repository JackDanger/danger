// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A spec and a future's clauses see the names that a plain clause does, and ordinary names aren't special.

#[derive(Clone, Copy)]
pub struct Point {
    pub x: u8,
}

impl Point {
    pub async fn later(self) -> Point
        ensures { (other : Self) → other ≡ self → other ≡ result }
    {
        self
    }

    #[total]
    pub async fn discard<T: Drop>(self, _it: T) {}

    pub fn by_triple(self) -> Point
        spec {
            λ run. partial (λ _ _. any_effects) (λ _ _. ⊤) run
                (λ _ self result. (other : Self) → other ≡ self → other ≡ result)
        }
    {
        self
    }

    pub fn by_rule(self) -> Point
        spec {
            λ run. total_if (λ _ _. ⊤) (λ _ _. any_effects) (λ _ _. ⊤) run
                (λ _ self result. (other : Self) → other ≡ self → other ≡ result)
        }
    {
        self
    }
}

pub async fn half(number: u8) -> u8
    requires contract { 0 < number }
{
    number / 2
}

/// Its mark is stated under the names of its captures.
#[total]
pub fn ready<T: Drop>(it: T) -> impl Future<Output = T> + Drop {
    async move { it }
}

pub fn with_pointer(step: fn(u8) -> u8)
    spec { λ run. partial (λ _ _. any_effects) (λ _ _. step-fn-is_total ≡ true) run (λ _ _ _. ⊤) }
{}

pub fn ignore(the: fn(u8) -> u8) {}
