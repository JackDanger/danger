// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A mark is a float from 0 up, as twice its bits, or the point halfway to the next, as one more.

/// Of a float's bits, which a mark leaves out.
pub(super) const SIGN: u64 = 0x8000_0000_0000_0000;

pub(super) const ONE: u64 = 0x7fe0_0000_0000_0000;
pub(super) const TWENTY: u64 = 0x8068_0000_0000_0000;
pub(super) const FORTY: u64 = 0x8088_0000_0000_0000;
pub(super) const INFINITE: u64 = 0xffe0_0000_0000_0000;

/// 2^-54
pub(super) const TINY: u64 = 0x7920_0000_0000_0000;

/// 2^-28
pub(super) const SMALL: u64 = 0x7c60_0000_0000_0000;

/// The first marks above pi / 2 and pi.
pub(super) const QUARTER_TURN: u64 = 0x7ff2_43f6_a888_5a31;
pub(super) const HALF_TURN: u64 = 0x8012_43f6_a888_5a31;

/// 2^62 and 2^-62. An angle with a larger tangent or a smaller cosine rounds as pi / 2 does.
pub(super) const STEEP: u64 = 0x87a0_0000_0000_0000;
pub(super) const NARROW: u64 = 0x7820_0000_0000_0000;

/// 745.5. From here on an exponential overflows or rounds to 0, and no logarithm is as large.
pub(super) const HUGE: u64 = 0x810e_9800_0000_0000;

/// Every tie between two of `f32`'s numbers has a multiple of this for its mark.
pub(super) const SHORT: u64 = 0x800_0000;

/// The mark is at `digits * 2^(twos - 1075)`.
pub(super) fn digits_and_twos(mark: u64) -> (u64, u64)
    ensures { (result.0 ≡ specs.marks.digits mark) × (result.1 ≡ specs.marks.twos mark) }
{
    let field = mark / 0x20_0000_0000_0000;
    let twos = if field > 0 { field - 1 } else { 0 };
    (mark - twos * 0x20_0000_0000_0000, twos)
}
