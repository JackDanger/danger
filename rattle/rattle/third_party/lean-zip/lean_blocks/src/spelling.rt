// Modified by Anthropic, 2026-12-13

//! The bits of a token under two codes.

use common::{distance_base, distance_extra, length_base, length_extra, length_symbol};
use crate::codes::assign;
use crate::tokens::{END, NEAR};

/// No token takes more bits. A part that has no code is said to take more.
pub(crate) const MOST_BITS: u64 = 56;

const MISSING: u8 = 57;

/// Room for what a `Spelling` looks up. A word is wider than its values, but takes one step less.
#[derive(Drop)]
pub(crate) struct Tables {
    // For a token's low nine bits: the code with a length's extra bits, and how many bits that is.
    firsts: [u64; 512],
    counts: [u8; 512],
    // For its high byte: what follows is `token / 512 * times - less`, in `total` bits.
    times: [u64; 256],
    less: [u64; 256],
    totals: [u64; 256],
}

impl Tables {
    pub(crate) fn new() -> Tables {
        Tables {
            firsts: [0; 512],
            counts: [0; 512],
            times: [0; 256],
            less: [0; 256],
            totals: [0; 256],
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Spelling<'a> {
    /// The lengths of the literal/length code and of the distance code.
    pub(crate) near: &'a [u8],
    pub(crate) far: &'a [u8],
    /// The code of the block's end.
    pub(crate) end: u16,
    tables: &'a Tables,
    ghost codes: { specs.WillDo near.now far.now },
    ghost ends: { specs.Says end (specs.at near.now 256) (specs.word near.now 256) },
    ghost firsts: { specs.SpellsFirsts near.now tables.now.firsts tables.now.counts },
    ghost seconds: { specs.SpellsSeconds far.now tables.now.times tables.now.less tables.now.totals },
}

impl<'a> Spelling<'a> {
    /// It is `None` unless the lengths make codes, and the block's end has a code.
    pub(crate) fn new(near: &'a [u8], far: &'a [u8], t: &'a mut Tables) -> Option<Spelling<'a>>
        requires { (257 ≤ length near.now) × (length near.now ≤ types.tokens-NEAR) × (length far.now ≤ 32) }
        ensures { specs.IfSome result (λ s. (s.near.now ≡ near.now) × (s.far.now ≡ far.now)) }
    {
        let (mut near_codes, mut far_codes) = ([0u16; NEAR], [0u16; 32]);
        if near[END] == 0
            || !assign(near, true, &mut near_codes)
            || !assign(far, true, &mut far_codes)
        {
            return None;
        }
        spell_firsts(near, &near_codes, &mut t.firsts, &mut t.counts);
        spell_seconds(far, &far_codes, &mut t.times, &mut t.less, &mut t.totals);
        Some(Spelling {
            near,
            far,
            end: near_codes[END],
            tables: t,
        })
    }

    /// The bits of a token, and how many.
    #[inline(always)]
    pub(crate) fn spell(&self, token: u32) -> (u64, u64)
        requires { specs.IsToken token }
        ensures says {
            result.1 ≤ types.spelling-MOST_BITS
            → specs.Says result.0 result.1 (specs.token_bits self.now.near.now self.now.far.now token)
              × specs.IsCoded self.now.near.now self.now.far.now token
        }
        ensures few { result.1 ≤ 2 * types.spelling-MISSING }
    {
        let (t, first, second) = (
            self.tables,
            (token % 512) as usize,
            (token / 0x100_0000) as usize,
        );
        let rest = token as u64 / 512 * t.times[second] - t.less[second];
        let count = t.counts[first] as u64;
        (rest << count | t.firsts[first], count + t.totals[second])
    }
}

fn spell_firsts(
    lengths: &[u8],
    codes: &[u16; NEAR],
    firsts: &mut [u64; 512],
    counts: &mut [u8; 512],
)
    requires sized { (257 ≤ length lengths.now) × (length lengths.now ≤ types.tokens-NEAR) }
    requires assigns { specs.Assigns lengths.now codes.now }
    ensures { specs.SpellsFirsts lengths.now firsts.new counts.new }
{
    let mut first = 0;
    'literals: while first < 256 {
        firsts[first] = codes[first] as u64;
        counts[first] = if lengths[first] == 0 {
            MISSING
        } else {
            lengths[first]
        };
        first += 1;
    }
    'lengths: while first < 512 {
        let len = first - 253;
        let symbol = length_symbol(len);
        if 257 + symbol < lengths.len() && lengths[257 + symbol] > 0 {
            let shift = lengths[257 + symbol];
            firsts[first] = codes[257 + symbol] as u64
                | ((len - length_base(symbol)) as u64) << shift;
            counts[first] = shift + length_extra(symbol) as u8;
        } else {
            counts[first] = MISSING;
        }
        first += 1;
    }
}

fn spell_seconds(
    far: &[u8],
    codes: &[u16; 32],
    times: &mut [u64; 256],
    less: &mut [u64; 256],
    totals: &mut [u64; 256],
)
    requires { specs.Assigns far.now codes.now }
    ensures { specs.SpellsSeconds far.now times.new less.new totals.new }
{
    (less[0], totals[0]) = (0, 0);
    let mut second = 1;
    'distances: while second < 31 {
        let symbol = second - 1;
        if symbol < far.len() && far[symbol] > 0 {
            let least = (distance_base(symbol) - 1 + (symbol + 1) * 32768) as u64;
            times[second] = 1 << far[symbol];
            less[second] = least * times[second] - codes[symbol] as u64;
            totals[second] = far[symbol] as u64 + distance_extra(symbol) as u64;
        } else {
            (times[second], less[second], totals[second]) = (0, 0, MISSING as u64);
        }
        second += 1;
    }
}
