// SPDX-License-Identifier: MIT OR Apache-2.0
// Modified by Anthropic, 2026-12-14

//! The remainder of floats.
//!
//! A finite float is a whole number of its own last places, and each last place is a power of two.
//! So if |x| is at least |y|, both are whole numbers of y's last places, and so is the remainder.

use crate::intrinsics::{bit_cast, copy_sign, rounding_cast};

#[inline]
const fn product_mod(a: u64, b: u64, modulus: u64) -> u64
    requires { 0 < modulus }
    ensures { result ≡ a * b % modulus }
{
    (a as u128 * b as u128 % modulus as u128) as u64
}

#[inline]
const fn scaled_mod(count: u64, gap: u64, modulus: u64) -> u64
    requires { gap < 2048 × 0 < modulus }
    ensures { result ≡ count * 2 ^ gap % modulus }
{
    if gap < 64 {
        return product_mod(count, 1 << gap, modulus);
    }

    // 2^gap is root^32 times 2^(gap % 32), and the root fits in a word.
    let root = 1 << (gap / 32);
    let power_2 = product_mod(root, root, modulus);
    let power_4 = product_mod(power_2, power_2, modulus);
    let power_8 = product_mod(power_4, power_4, modulus);
    let power_16 = product_mod(power_8, power_8, modulus);
    let power_32 = product_mod(power_16, power_16, modulus);
    let rest = product_mod(count, 1 << (gap % 32), modulus);
    product_mod(rest, power_32, modulus)
}

macro_rules! remainder {
    (
        $T:ident $Bits:ident $format:path, $remainder:ident $split:ident $sign:literal
        $fraction:literal $infinity:literal $nan:literal
    ) => {
        /// Gives `(count, twos)` for a finite float's bits, with no sign. That float is `count * 2^twos`
        /// times the least one above 0.
        #[inline]
        const fn $split(size: $Bits) -> (u64, u64)
            ensures {
                (result.1 * 2 ^ $fraction + result.0 ≡ size)
                × result.0 < 2 * 2 ^ $fraction
                × (0 < result.1 → 2 ^ $fraction ≤ result.0)
            }
        {
            let field = size as u64 >> $fraction;
            let fraction = size as u64 % (1 << $fraction);
            if field == 0 { (fraction, 0) } else { ((1 << $fraction) + fraction, field - 1) }
        }

        pub(crate) const fn $remainder(x: $T, y: $T) -> $T
            ensures { specs.f64.forget_nan_bits result ≡ specs.floats.rem ( $format ) x y }
        {
            let x_size = bit_cast::<$T, $Bits>(x) % (1 << $sign);
            let y_size = bit_cast::<$T, $Bits>(y) % (1 << $sign);
            if x_size >= $infinity || y_size > $infinity || y_size == 0 {
                return bit_cast::<$Bits, $T>($nan);
            }
            if x_size < y_size {
                return x;
            }

            let (x_count, x_twos) = $split(x_size);
            let (y_count, y_twos) = $split(y_size);
            let places = scaled_mod(x_count, x_twos - y_twos, y_count);

            // Two floats that differ only in their lowest bit are one last place apart. Nothing here rounds.
            let even = y_size - y_size % 2;
            let place = bit_cast::<$Bits, $T>(even + 1) - bit_cast::<$Bits, $T>(even);
            copy_sign(rounding_cast::<u64, $T>(places) * place, x)
        }
    };
}

remainder!(f32 u32 specs::Numbers::F64::Methods::binary32, remainder_f32 split_f32 31 23 0x7f80_0000 0x7fc0_0000);
remainder!(
    f64 u64 specs::Numbers::F64::Methods::binary64, remainder_f64 split_f64 63 52
    0x7ff0_0000_0000_0000 0x7ff8_0000_0000_0000
);
