// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A power of two, spelled as an `f32` by the last operation on `f64`s.
//!
//! For a whole n and a fraction f, the bits of 2^(n + f) are `(n + 126 + 2^f) * 2^23`. So adding 2^29 to that sum
//! rounds it as an `f32` would, and leaves those bits in the low word, with nothing to scale or convert.

use crate::intrinsics::truncating_cast;
use crate::num::MaybeNan;
use crate::num::elementary::double::bits_of_number;
use crate::num::elementary::exact::Real;

/// Adding this, 1.5 * 2^47, rounds to a multiple of 1/32, whose count is then in the low bits.
const WHOLE_32NDS: Real = 211106232532992.0;

/// The same plus 23/16, which is about 1 / ln(2).
const CENTERED: Real = 211106232532993.4375;

/// `2^9 + 2^-24 + 2^-36`. Added to a significand within 2^-36 of a tie, it leaves bits 8 to 19 clear.
const TIES: Real = 512.0000000596192;

/// Row j is for the fractions from j / 32 to the next. The columns are together so that one address serves for both.
struct Columns {
    /// The power at the row's middle, times the polynomial's last coefficient.
    factors: [f64; 32],
    /// `2^29 + 126 + 23 / 16 - j / 32`.
    lifts: [f64; 32],
}

const COLUMNS: &Columns = &Columns {
    factors: [
        0.009757938110620068, 0.009971609131985986, 0.010189958939469829, 0.010413089985146746,
        0.010641106964500198, 0.010874116865546214, 0.011112229019033318, 0.011355555149741679,
        0.011604209428905592, 0.01185830852778384, 0.012117971672403104, 0.01238332069950009,
        0.012654480113688643, 0.012931577145878646, 0.01321474181297413, 0.013504106978878595,
        0.013799808416836194, 0.014101984873137987, 0.014410778132223193, 0.014726333083205978,
        0.015048797787858977, 0.015378323550085466, 0.015715064986912792, 0.016059180101040325,
        0.016410830354976036, 0.01677018074679644, 0.017137399887565446, 0.01751266008044851,
        0.017896137401559105, 0.018288011782575542, 0.018688467095166836, 0.019097691237267272,
    ],
    lifts: [
        536871039.4375, 536871039.40625, 536871039.375, 536871039.34375, 536871039.3125,
        536871039.28125, 536871039.25, 536871039.21875, 536871039.1875, 536871039.15625,
        536871039.125, 536871039.09375, 536871039.0625, 536871039.03125, 536871039.0,
        536871038.96875, 536871038.9375, 536871038.90625, 536871038.875, 536871038.84375,
        536871038.8125, 536871038.78125, 536871038.75, 536871038.71875, 536871038.6875,
        536871038.65625, 536871038.625, 536871038.59375, 536871038.5625, 536871038.53125,
        536871038.5, 536871038.46875,
    ],
};

/// 2^(y + 1/64), unless it is too near a tie, as it is once in 4,000 times. That half of a row makes rounding `y`
/// find the row that the exponent lies in, so that no row spans two binades.
#[inline(always)]
pub(super) fn raised(y: Real) -> Option<f32>
    ensures { specs.settled_model.Raises y result }
{
    let shifted = y + WHOLE_32NDS;
    let row = (bits_of_number(shifted) % 32) as usize;
    let mark = shifted - CENTERED;

    // To the fourth degree, 24 e^(z - 1) is `(z^2 + 3)^2 + 8 z`. This is that with each z over ln(2).
    let z = y - mark;
    let side = z.mul_add(z, 6.244106943016823);
    let growth = side.mul_add(side, z * 24.022245657255244);

    let factor = MaybeNan::new(COLUMNS.factors[row]);
    if bits_of_number(growth.mul_add(factor, TIES)) & 0xf_ff00 == 0 {
        return None;
    }
    let sum = growth.mul_add(factor, mark + MaybeNan::new(COLUMNS.lifts[row]));
    Some(f32::from_bits(truncating_cast(bits_of_number(sum))))
}
