// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lanes of `f32` as lanes of `f64`, and back. A cast would go one lane at a time, so this moves their bits.

use super::floats::{Bits, Flags, bits};
use super::four::{Reals, Words, words};
use crate::simd::casts::{halves_to_words, words_to_halves};
use crate::simd::shuffles::recount;
use crate::simd::{LaneCount, SupportedLaneCount};

ghost { from Rattle.core.specs.Numbers.Elementary.Models.Floats use Each, flag };
ghost { from Rattle.core.specs.Numbers.Elementary.Models.Four use real, word };
ghost { from Rattle.core.specs.Numbers.Elementary.Models.Wide use IsFew, word_for };

pub(super) const SIGN: u32 = 0x8000_0000;

/// Gives each lane a word. Four lanes need only the first vector, and eight take turns, so none moves far.
#[inline(always)]
pub(super) fn spread<const N: usize>(x: Bits<N>) -> (Words, Words)
where
    LaneCount<N>: SupportedLaneCount,
    requires { IsFew N }
    ensures { Each N λ i. word_for N result.0.lanes result.1.lanes i ≡ word x.lanes i }
{
    if N == 4 {
        let lanes = recount::<u32, N, 4>(x.lanes).cast();
        return (Words { lanes }, Words { lanes });
    }

    let both = Words {
        lanes: halves_to_words(recount::<u32, N, 8>(x.lanes)),
    };
    (both.low_half(), both >> 32)
}

/// It undoes `spread`, for the words' low halves and for their high ones.
#[inline(always)]
fn halves<const N: usize>(first: Words, second: Words) -> (Bits<N>, Bits<N>)
where
    LaneCount<N>: SupportedLaneCount,
    requires { IsFew N }
    ensures {
        Each N λ i.
            let whole = word_for N first.lanes second.lanes i in
            (word result.0.lanes i ≡ whole % 2 ^ 32) × (word result.1.lanes i ≡ whole / 2 ^ 32)
    }
{
    if N == 4 {
        let low = recount::<u32, 4, N>(first.lanes.cast());
        let high = recount::<u32, 4, N>((first >> 32).lanes.cast());
        return (Bits { lanes: low }, Bits { lanes: high });
    }

    let (low, high) = (
        first.low_half() + (second << 32),
        (first >> 32) + second.high_half(),
    );
    let low = recount::<u32, 8, N>(words_to_halves(low.lanes));
    let high = recount::<u32, 8, N>(words_to_halves(high.lanes));
    (Bits { lanes: low }, Bits { lanes: high })
}

/// The normal numbers above 0 that have these bits as `f32`s. Smaller bits give numbers from 2^-127 on, and
/// `narrowed` gives the same bits back.
#[inline(always)]
pub(super) fn widened(x: Words) -> Reals
    ensures { specs.four.Each λ i. real result.lanes i ≡ specs.wide_model.widened (word x.lanes i) }
{
    Reals::from_bits((x << 29) + words(0x3800_0000_0000_0000))
}

/// It takes 896 from the exponent, as far as nine bits show, and adds what `is_clear` does: a little over half of an
/// `f32`'s last place.
const NARROWING: u64 = 0x0800_0000_1004_0000;

/// From the bits of estimates to those of the nearest `f32`s, which have to be normal, and whether each is clear.
#[inline(always)]
pub(super) fn narrowed<const N: usize>(first: Words, second: Words) -> (Bits<N>, Flags<N>)
where
    LaneCount<N>: SupportedLaneCount,
    requires { IsFew N }
    ensures {
        Each N λ i.
            (word result.0.lanes i, flag result.1.lanes i)
            ≡ specs.wide_model.narrowed (word_for N first.lanes second.lanes i)
    }
{
    let more = words(NARROWING);
    let (low, high) = halves::<N>(first + more, second + more);
    (
        (high << bits(3)) + (low >> bits(29)) + (high & bits(SIGN)),
        bits(0).is_below(low & bits(0x1ff8_0000)),
    )
}

/// The same for any estimates. One isn't sure unless its size is from 2^-125 to 2^125.
#[inline(always)]
pub(super) fn narrowed_if_moderate<const N: usize>(
    first: Words,
    second: Words,
) -> (Bits<N>, Flags<N>)
where
    LaneCount<N>: SupportedLaneCount,
    requires { IsFew N }
    ensures {
        Each N λ i.
            (word result.0.lanes i, flag result.1.lanes i)
            ≡ specs.lane_model.narrowed_if_moderate (word_for N first.lanes second.lanes i)
    }
{
    let more = words(NARROWING);
    let (low, high) = halves::<N>(first + more, second + more);
    let is_moderate = ((high << bits(1)) + bits(0x7fa0_0000)).is_below(bits(0x1f20_0000));
    (
        (high << bits(3)) + (low >> bits(29)) + (high & bits(SIGN)),
        bits(0).is_below(low & bits(0x1ff8_0000)) & is_moderate,
    )
}
