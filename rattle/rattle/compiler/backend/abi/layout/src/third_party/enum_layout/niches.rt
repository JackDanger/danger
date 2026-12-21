// Modified by Anthropic, 2026-12-14

//! Adapted from rustc's reservation of a niche.

ghost { from Rattle.layout.specs.Internal.Tags use IsNarrow };
ghost { from Rattle.layout.specs.Internal.Variants use first_tag_in, niche_after };
ghost { from Rattle.layout.specs.Shape use niche_of };
ghost { from RattleLanguage.Bytes use end_of, range };
ghost { from RattleLanguage.Layout.Rules use takes_the_end };
ghost { from RattleLanguage.Layout.Scalars use niche };

use crate::layout::Niche;
use crate::tags::{modulus, narrow, wrap};

/// Takes numbers from a niche. It gives the first of them, and the niche that is left.
#[inline]
pub(crate) fn take_tags(gap: Niche, count: u64) -> (u128, Niche)
    requires enough { count ≤ gap.count }
    requires narrow { IsNarrow gap.size }
    requires wraps_once { end_of (niche_of gap).numbers < 2 ^ 65 }
    ensures first { result.0 ≡ first_tag_in (niche_of gap) count }
    ensures small { result.0 < 2 ^ 65 }
    ensures left { niche_of result.1 ≡ niche_after (niche_of gap) count }
{
    let start = start_of(gap);
    let left = gap.count - count;
    if takes_the_end(gap, count) {
        return (start + left as u128, Niche { count: left, ..gap });
    }
    (
        start,
        with_start(Niche { count: left, ..gap }, start + count as u128),
    )
}

#[inline]
fn start_of(gap: Niche) -> u128
    ensures value { result ≡ (niche_of gap).numbers.start }
    ensures small { result < 2 ^ 65 }
{
    if gap.has_wrapped {
        gap.first as u128 + 0x1_0000_0000_0000_0000
    } else {
        gap.first as u128
    }
}

#[inline]
fn with_start(gap: Niche, start: u128) -> Niche
    requires { start < 2 ^ 65 }
    ensures { niche_of result ≡ niche (range gap.offset gap.size) (range start gap.count) }
{
    if start < 0x1_0000_0000_0000_0000 {
        return Niche {
            first: start as u64,
            has_wrapped: false,
            ..gap
        };
    }
    Niche {
        first: narrow(start - 0x1_0000_0000_0000_0000),
        has_wrapped: true,
        ..gap
    }
}

/// A niche at the start of a type.
#[inline]
pub(crate) fn niche_in_front(size: u64, first: u128, count: u128) -> Niche
    requires first { first < 2 ^ 64 }
    requires count { count < 2 ^ 64 }
    ensures { niche_of result ≡ niche (range 0 size) (range first count) }
{
    Niche {
        offset: 0,
        size,
        first: narrow(first),
        count: narrow(count),
        has_wrapped: false,
    }
}

/// Whether to take tags from a niche's end and not from its start. This keeps them near zero.
fn takes_the_end(gap: Niche, wanted: u64) -> bool
    requires narrow { IsNarrow gap.size }
    requires enough { wanted ≤ gap.count }
    ensures { result ≡ takes_the_end (niche_of gap) wanted }
{
    let count = modulus(gap.size);
    let start = start_of(gap);
    let end = start + gap.count as u128;
    let first_valid = wrap(end, count);
    let last_valid = wrap(start + count - 1, count);

    if wanted == 1 && (first_valid != 0 || last_valid != 1) {
        return from_zero(end - 1, count) <= from_zero(start, count);
    }
    if first_valid > last_valid {
        return false;
    }
    if first_valid + last_valid < count {
        return wanted as u128 <= first_valid;
    }
    count < last_valid + wanted as u128
}

#[inline]
fn from_zero(number: u128, count: u128) -> u128
    requires { 0 < count }
    ensures { result ≡ min (number % count) (count - number % count) }
{
    let wrapped = wrap(number, count);
    wrapped.min(count - wrapped)
}
