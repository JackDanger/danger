// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The nearest `Duration` to a float of seconds.

use super::{Duration, NANOS_PER_SECOND};
use crate::intrinsics::{saturating_cast, truncating_cast};

#[inline]
pub(super) fn nearest(secs: f64) -> Duration
    requires { specs.duration.has_seconds secs ≡ true }
    ensures { specs.duration.IsOfSize secs result }
{
    // The value is the 53 digits over 2^(1075 - exponent).
    let bits = secs.to_bits();
    let exponent = bits >> 52;
    if exponent >= 1075 {
        return Duration::from_secs(saturating_cast(secs));
    }
    let (digits, scale) = (bits % (1 << 52) + (1 << 52), 1075 - exponent);
    if scale < 64 {
        return of_fraction(digits, scale);
    }
    if secs < 1e-10 {
        return Duration::ZERO;
    }
    of_small_fraction(digits, scale)
}

/// The part below a second moves to the top of a word, so that its nanoseconds are the high word of a product.
#[inline]
fn of_fraction(digits: u64, scale: u64) -> Duration
    requires { digits < 2 ^ 53 × 0 < scale × scale < 64 }
    ensures { specs.duration.IsNearest (specs.duration.nanos result) (digits * 10 ^ 9) (2 ^ scale) }
{
    let product = truncating_cast::<u64, u128>(digits << (64 - scale)) * 1_000_000_000;
    let (below, rest): (u64, u64) = (truncating_cast(product >> 64), truncating_cast(product));
    let nanos: u32 = truncating_cast(below + (rest > (1 << 63) - below % 2) as u64);
    let secs = digits >> scale;
    if nanos < NANOS_PER_SECOND { Duration { secs, nanos } } else { Duration { secs: secs + 1, nanos: 0 } }
}

fn of_small_fraction(digits: u64, scale: u64) -> Duration
    requires { digits < 2 ^ 53 × 64 ≤ scale × scale < 128 }
    ensures { specs.duration.IsNearest (specs.duration.nanos result) (digits * 10 ^ 9) (2 ^ scale) }
{
    let product = truncating_cast::<u64, u128>(digits) * 1_000_000_000;
    let below = product >> scale;
    let rest = product - (below << scale);
    let nanos = below + (rest + below % 2 > 1 << (scale - 1)) as u128;
    Duration { secs: 0, nanos: truncating_cast(nanos) }
}
