// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests have contracts and goals, like any function.

#[total]
pub fn half(even: u8) -> u8
    requires { even % 2 ≡ 0 }
    ensures { result + result ≡ even }
{
    even / 2
}

#[cfg(test)]
mod tests {
    use super::half;

    #[total]
    fn double(number: u8) -> u8
        requires { number < 128 }
        ensures { result ≡ number + number }
    {
        number + number
    }

    /// It is proved to pass.
    #[test]
    #[total]
    fn undoes_doubling() {
        let mut number = 0;
        while number < 128 {
            assert!(half(double(number)) == number);
            number += 1;
        }
    }

    #[test]
    fn keeps_zero() -> u8
        ensures { result ≡ 0 }
    {
        half(0)
    }

    #[test]
    fn halves_a_boxed_number() {
        let boxed = Box::new(half(8));
        assert_eq!(*boxed, 4);
    }
}
