// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Square roots, which round down, by Newton's method. From any guess, its step gives the root or more.

use crate::intrinsics::{leading_zeros, truncating_cast, wrapping_add, wrapping_mul, wrapping_sub};

/// The roots of 64 to 256, times 2^12 and rounded. The last is one less, to fit.
const ROOTS: &[u16; 193] = &[
    32768, 33023, 33276, 33527, 33776, 34024, 34270, 34514, 34756, 34996, 35235, 35472, 35708, 35942, 36175, 36406,
    36636, 36864, 37091, 37316, 37540, 37763, 37985, 38205, 38424, 38642, 38858, 39073, 39287, 39500, 39712, 39923,
    40132, 40341, 40548, 40755, 40960, 41164, 41368, 41570, 41771, 41972, 42171, 42369, 42567, 42763, 42959, 43154,
    43348, 43541, 43733, 43925, 44115, 44305, 44494, 44682, 44869, 45056, 45242, 45427, 45611, 45795, 45977, 46160,
    46341, 46522, 46702, 46881, 47059, 47237, 47415, 47591, 47767, 47942, 48117, 48291, 48465, 48637, 48809, 48981,
    49152, 49322, 49492, 49661, 49830, 49998, 50166, 50332, 50499, 50665, 50830, 50995, 51159, 51323, 51486, 51649,
    51811, 51972, 52134, 52294, 52454, 52614, 52773, 52932, 53090, 53248, 53405, 53562, 53719, 53874, 54030, 54185,
    54340, 54494, 54647, 54801, 54954, 55106, 55258, 55410, 55561, 55712, 55862, 56012, 56162, 56311, 56459, 56608,
    56756, 56903, 57051, 57198, 57344, 57490, 57636, 57781, 57926, 58071, 58215, 58359, 58503, 58646, 58789, 58931,
    59073, 59215, 59357, 59498, 59639, 59779, 59919, 60059, 60199, 60338, 60477, 60615, 60753, 60891, 61029, 61166,
    61303, 61440, 61576, 61712, 61848, 61984, 62119, 62254, 62388, 62523, 62657, 62790, 62924, 63057, 63190, 63323,
    63455, 63587, 63719, 63850, 63982, 64113, 64243, 64374, 64504, 64634, 64763, 64893, 65022, 65151, 65279, 65408,
    65535,
];

/// It has 17 correct bits, so that one step is nearly always enough.
#[inline]
const fn guess(n: u64) -> u64
    ensures { 2 ≤ result × result < 2 ^ 32 }
{
    let pairs = leading_zeros(n | 1) / 2 % 32;
    let scaled = n << (2 * pairs);

    let top = (scaled >> 56) as usize;
    let place = if top < 64 { 0 } else { top - 64 };
    let (below, above) = (ROOTS[place] as u64, ROOTS[place + 1] as u64);
    let between = wrapping_mul(wrapping_sub(above, below), (scaled >> 40) % 0x1_0000);
    let scaled_root: u32 = truncating_cast(wrapping_add(below << 16, between));

    let root = scaled_root as u64 >> pairs;
    if root < 2 { 2 } else { root }
}

#[inline]
const fn of_u64(n: u64) -> u64
    ensures { (result * result ≤ n) × (n < (result + 1) * (result + 1)) }
{
    let near = guess(n);
    let step = (near + n / near) / 2;
    let mut root = if step > 0xffff_ffff { 0xffff_ffff } else { step };
    loop {
        root -= (root * root > n) as u64;
        if root * root <= n {
            return root;
        }
        root = (root + n / root) / 2;
    }
}

/// The guess is the root of the highest 64 bits, so the step divides only 64 bits.
const fn of_u128(n: u128) -> u128
    ensures { (result * result ≤ n) × (n < (result + 1) * (result + 1)) }
{
    let high = (n >> 64) as u64;
    if high == 0 {
        return of_u64(n as u64) as u128;
    }

    let pairs = high.highest_place() / 2 + 1;
    let high_root = of_u64((n >> (2 * pairs)) as u64);
    let near = (high_root as u128) << pairs;
    let step = near + (((n - near * near) >> (pairs + 1)) as u64 / high_root) as u128;

    let mut root = if step > 0xffff_ffff_ffff_ffff { 0xffff_ffff_ffff_ffff } else { step as u64 };
    root -= (square(root) > n) as u64;
    while square(root) > n {
        root -= 1;
    }
    root as u128
}

#[inline]
const fn square(n: u64) -> u128
    ensures { result ≡ n * n }
{
    n as u128 * n as u128
}

macro_rules! roots {
    ($from:ident, $Wide:ident: $($T:ident)*) => {$(
        impl $T {
            #[inline]
            pub(super) const fn root(self) -> $T
                ensures { (result * result ≤ self) × (self < (result + 1) * (result + 1)) }
            {
                $from(self as $Wide) as $T
            }
        }
    )*};
}

roots!(of_u64, u64: u8 u16 u32 u64 usize);
roots!(of_u128, u128: u128);
