// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 0

#![dialect(Rust)]

macro_rules! checks {
    ($($name:ident: $type:ty, $bits:literal;)*) => {$(
        fn $name() -> bool {
            let zero: $type = 0;
            let mut is_right = zero.leading_zeros() == $bits && zero.trailing_zeros() == $bits;
            for shift in 0..$bits as u32 {
                let bit = (zero + 1) << shift;
                is_right &= bit.trailing_zeros() == shift && bit.leading_zeros() == $bits - 1 - shift;
                is_right &= (!zero << shift).trailing_zeros() == shift && (bit | 1).leading_zeros() == $bits - 1 - shift;
                if bit > 0 {
                    is_right &= <$type>::MAX / bit == <$type>::MAX >> shift && <$type>::MAX % bit == bit - 1;
                    is_right &= <$type>::MIN / bit == <$type>::MIN >> shift && 1 / bit == 1 >> shift;
                    is_right &= bit / 7 * 7 + bit % 7 == bit && bit % 7 == 1 << (shift % 3);
                }
            }
            is_right
        }
    )*};
}

checks! { a: u8, 8; b: i16, 16; c: u32, 32; d: i64, 64; e: u64, 64; f: u128, 128; }

fn main() -> u8 {
    let (minus, two) = (-7i32, 2);
    let answers = [a(), b(), c(), d(), e(), f(), minus / two == -3 && minus % two == -1];
    answers.iter().fold(0, |bits, it| 2 * bits + !*it as u8)
}
