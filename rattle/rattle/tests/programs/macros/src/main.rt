// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proofs about code that macros wrote, with a computed constant and a `char`.

#![total]

const BASE: u8 = u8::MAX / 25;

macro_rules! check {
    ($condition:expr) => {
        if !$condition {
            core::process::abort()
        }
    };
}

/// Its `value` outlives the call, but the caller can't see it.
macro_rules! let_double {
    ($name:ident = $half:expr) => {
        let value = $half;
        let $name = value + value;
    };
}

macro_rules! digits {
    ($($text:literal => $number:literal),*) => {
        fn digit(text: char) -> Option<u8> {
            match text {
                $($text => Some($number),)*
                _ => None,
            }
        }
    };
}

digits!('0' => 0, '1' => 1);

fn double_of_next(value: u8) -> u8
    requires { value < 100 }
    ensures { result ≡ 2 * value + 2 }
{
    check!(value < 120);
    let_double!(twice = value + 1);
    prove! { twice ≡ 2 * value + 2 };
    twice
}

fn main() -> u8
    ensures { result ≡ 20 }
{
    let _digits = (digit('1'), Some('1'), Some(1u32));
    double_of_next(BASE - 1)
}
