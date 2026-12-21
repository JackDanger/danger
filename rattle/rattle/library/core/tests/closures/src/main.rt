// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure may require what is true wherever the library calls it.

use core::array::from_fn;

fn xor(left: [u8; 4], right: [u8; 4]) -> [u8; 4] {
    from_fn(|index| left[index] ^ right[index])
}

fn nothing<T, const N: usize>() -> [Option<T>; N]
    ensures { specs.Each (λ it. it ≡ None) result }
{
    from_fn(
        |_index: usize| -> Option<T>
            ensures { result ≡ None }
        { None },
    )
}

fn halves(first: u8, second: u8) -> [u8; 2]
    ensures { result ≡ [ first / 2, second / 2 ] }
{
    [first, second].map(
        |number: u8| -> u8
            ensures { result ≡ number / 2 }
        { number / 2 },
    )
}

fn successor(digit: u8) -> Option<u8>
    requires { digit < 10 }
{
    Some(digit).map(
        |number: u8| -> u8
            requires { number < 10 }
        { number + 1 },
    )
}

/// The closure needn't be callable if it isn't called.
fn or_share(given: Result<u8, u8>) -> u8
    requires { given ≢ Err 0 }
{
    given.unwrap_or_else(
        |parts: u8| -> u8
            requires { 0 < parts }
        { 100 / parts },
    )
}

fn are_digits(numbers: &[u8]) -> bool {
    (0..numbers.len()).all(
        move |index: usize| -> bool
            requires { index < length numbers.now }
            ensures { after.numbers ≡ numbers }
        { numbers[index] < 10 },
    )
}

fn main() -> u8 {
    let is_right = are_digits(&xor([1, 2, 3, 4], [4, 3, 2, 1]))
        && are_digits(&halves(18, 3))
        && nothing::<u8, 2>()[1].is_none()
        && successor(4).unwrap_or(0) == 5
        && or_share(Err(4)) == 25;
    if is_right { 0 } else { 1 }
}
