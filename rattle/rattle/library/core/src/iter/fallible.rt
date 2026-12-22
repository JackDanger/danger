// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a step of `try_fold` may return.

#[default_in_dyn]
pub trait Fallible {
    type Success;

    ghost succeed_gives: { Self-Success → Self → Type 0 } = { λ _ _. ⊤ };
    ghost success_of_gives: { Self → Result Self-Success Self → Type 0 } = { λ _ _. ⊤ };

    fn succeed(value: Self::Success) -> Self
        ensures { succeed_gives value result };

    /// A failure is given back whole.
    fn success_of(outcome: Self) -> Result<Self::Success, Self>
        ensures { success_of_gives outcome result };
}

impl<T> Fallible for Option<T> {
    type Success = T;

    ghost succeed_gives = { λ value it. it ≡ Some value };
    ghost success_of_gives = { λ it parts. parts ≡ elim it [ Some value ↦ Ok value | None ↦ Err None ] };

    fn succeed(value: T) -> Self {
        Some(value)
    }

    fn success_of(outcome: Self) -> Result<T, Self> {
        match outcome {
            Some(value) => Ok(value),
            None => Err(None),
        }
    }
}

impl<T, E> Fallible for Result<T, E> {
    type Success = T;

    ghost succeed_gives = { λ value it. it ≡ Ok value };
    ghost success_of_gives = {
        λ it parts. parts ≡ elim it [ Ok value ↦ Ok value | Err error ↦ Err (Err error) ]
    };

    fn succeed(value: T) -> Self {
        Ok(value)
    }

    fn success_of(outcome: Self) -> Result<T, Self> {
        match outcome {
            Ok(value) => Ok(value),
            Err(error) => Err(Err(error)),
        }
    }
}
