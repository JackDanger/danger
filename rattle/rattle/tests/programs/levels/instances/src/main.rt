// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! It uses a function and a type at two levels each.

use leveled::{Handler, at_either, at_least_one, byte_of, seven, twice};
use lists::{apply, apply_any};

fn ignore(_x: u8) {}

fn at_the_greater() {
    at_either::<0, 1>(&Handler { pointer: ignore });
    at_either::<2, 1>(&Handler { pointer: ignore });
    at_least_one::<0>(&Handler { pointer: ignore });
    at_least_one::<2>(&Handler { pointer: ignore });
}

fn main() -> u8
    ensures { result ≡ 19 }
{
    let low = |y: u8| -> u8
        requires { y ≡ 2 }
        ensures { result ≡ y }
    {
        y
    };
    let high = |y: u8| -> u8
        requires { (P : ℕ → Type 0) → P 2 → P y }
        ensures { result ≡ y }
    {
        y
    };
    let any = |y: u8| -> u8
        requires { y ≡ 1 }
        ensures { result ≡ y }
    {
        y
    };

    at_the_greater();

    let functions = apply::<_, 0, _>(&low, 2) + apply::<_, 1, _>(&high, 2) + apply_any(&any, 1);
    functions + byte_of(&twice(seven::<_, 0>())) + byte_of(&twice(seven::<_, 1>()))
}
