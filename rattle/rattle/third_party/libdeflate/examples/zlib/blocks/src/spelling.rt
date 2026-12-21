// deflate_compress.c - a compressor for DEFLATE
//
// Copyright 2016 Eric Biggers
//
// Permission is hereby granted, free of charge, to any person
// obtaining a copy of this software and associated documentation
// files (the "Software"), to deal in the Software without
// restriction, including without limitation the rights to use,
// copy, modify, merge, publish, distribute, sublicense, and/or sell
// copies of the Software, and to permit persons to whom the
// Software is furnished to do so, subject to the following
// conditions:
//
// The above copyright notice and this permission notice shall be
// included in all copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND,
// EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES
// OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
// NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT
// HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY,
// WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
// FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR
// OTHER DEALINGS IN THE SOFTWARE.
// Modified by Anthropic, 2026-12-14

//! The bits of a token under two codes.

use common::{distance_base, distance_extra, length_base, length_extra, length_symbol};
use crate::codes::assign;
use crate::tokens::{END, NEAR};
use crate::wide::{CODES, EXTRAS, MATCHES};

/// No token takes more bits. A part that has no code is said to take more.
pub(crate) const MOST_BITS: u64 = 56;

const MISSING: u8 = 57;

/// Room for what a `Spelling` looks up. A word is wider than its values, but takes one step less.
#[derive(Drop)]
pub(crate) struct Tables {
    // For a token's low nine bits: the code with a length's extra bits, and how many bits that is.
    firsts: [u64; 512],
    counts: [u8; 512],
    // For its high nine bits: what follows is `token / 512 * times - less`, in `total` bits.
    times: [u64; 512],
    less: [u64; 512],
    totals: [u64; 512],
    // For `put_wide`, if it is used.
    is_wide: bool,
    pub(crate) codes: [u16; CODES],
    pub(crate) symbols: [u8; 256],
}

impl Tables {
    pub(crate) fn new(is_wide: bool) -> Tables {
        Tables {
            firsts: [0; 512],
            counts: [0; 512],
            times: [0; 512],
            less: [0; 512],
            totals: [0; 512],
            is_wide,
            codes: [0; CODES],
            symbols: [0; 256],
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
    pub(crate) tables: &'a Tables,
    /// Whether the tables for `put_wide` are filled.
    pub(crate) is_wide: bool,
    ghost codes: { specs.WillDo near.now far.now },
    ghost ends: { specs.Says end (specs.at near.now 256) (specs.word near.now 256) },
    ghost firsts: { specs.SpellsFirsts near.now tables.now.firsts tables.now.counts },
    ghost seconds: {
        specs.SpellsSeconds near.now far.now tables.now.times tables.now.less tables.now.totals
    },
    ghost wide: { is_wide ≡ true → specs.SpellsWide near.now far.now tables.now.codes tables.now.symbols },
}

impl<'a> Spelling<'a> {
    /// It is `None` unless both codes are whole, and the block's end has a code.
    pub(crate) fn new(near: &'a [u8], far: &'a [u8], t: &'a mut Tables) -> Option<Spelling<'a>>
        requires { (257 ≤ length near.now) × (length near.now ≤ types.tokens-NEAR) × (length far.now ≤ 32) }
        ensures { specs.IfSome result (λ s. (s.near.now ≡ near.now) × (s.far.now ≡ far.now)) }
    {
        let (mut near_codes, mut far_codes) = ([0u16; NEAR], [0u16; 32]);
        if near[END] == 0 || !assign(near, &mut near_codes) || !assign(far, &mut far_codes) {
            return None;
        }
        spell_firsts(near, &near_codes, &mut t.firsts, &mut t.counts);
        spell_seconds(
            near,
            &near_codes,
            far,
            &far_codes,
            &mut t.times,
            &mut t.less,
            &mut t.totals,
        );
        let is_wide = t.is_wide;
        if is_wide {
            spell_wide(
                near,
                &near_codes,
                far,
                &far_codes,
                &mut t.codes,
                &mut t.symbols,
            );
        }
        Some(Spelling {
            near,
            far,
            end: near_codes[END],
            tables: t,
            is_wide,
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
            (token / 0x80_0000) as usize,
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
    near: &[u8],
    near_codes: &[u16; NEAR],
    far: &[u8],
    far_codes: &[u16; 32],
    times: &mut [u64; 512],
    less: &mut [u64; 512],
    totals: &mut [u64; 512],
)
    requires sized { 256 ≤ length near.now }
    requires assigns { specs.Assigns near.now near_codes.now × specs.Assigns far.now far_codes.now }
    ensures { specs.SpellsSeconds near.now far.now times.new less.new totals.new }
{
    (less[0], totals[0]) = (0, 0);
    let mut second = 2;
    'distances: while second < 62 {
        let symbol = second / 2 - 1;
        if symbol < far.len() && far[symbol] > 0 {
            let least = (distance_base(symbol) - 1 + (symbol + 1) * 32768) as u64;
            times[second] = 1 << far[symbol];
            less[second] = least * times[second] - far_codes[symbol] as u64;
            totals[second] = far[symbol] as u64 + distance_extra(symbol) as u64;
        } else {
            (times[second], less[second], totals[second]) = (0, 0, MISSING as u64);
        }
        second += 1;
    }
    let mut byte = 0;
    'literals: while byte < 256 {
        times[256 + byte] = 1;
        less[256 + byte] = (256 + byte as u64) * 16384 - near_codes[byte] as u64;
        totals[256 + byte] = if near[byte] == 0 { MISSING } else { near[byte] } as u64;
        byte += 1;
    }
}

/// The symbol's code with a one above it, or 0.
#[inline(always)]
fn marked(lengths: &[u8], codes: &[u16], symbol: usize) -> u16
    requires { specs.Assigns lengths.now codes.now × (symbol < length codes.now) }
    ensures { specs.Marks lengths.now symbol result }
{
    if symbol < lengths.len() && lengths[symbol] > 0 {
        codes[symbol] + (1 << lengths[symbol])
    } else {
        0
    }
}

fn spell_wide(
    near: &[u8],
    near_codes: &[u16; NEAR],
    far: &[u8],
    far_codes: &[u16; 32],
    codes: &mut [u16; CODES],
    symbols: &mut [u8; 256],
)
    requires { specs.Assigns near.now near_codes.now × specs.Assigns far.now far_codes.now }
    ensures { specs.SpellsWide near.now far.now codes.new symbols.new }
{
    let mut byte = 0;
    'bytes: while byte < 256 {
        codes[byte] = marked(near, near_codes, byte);
        symbols[byte] = 32 + length_symbol(byte + 3) as u8;
        byte += 1;
    }
    (codes[MATCHES], codes[EXTRAS]) = (1, 0);
    let mut k = 0;
    'distances: while k < 30 {
        codes[MATCHES + 1 + k] = marked(far, far_codes, k);
        codes[EXTRAS + 1 + k] = distance_extra(k) as u16;
        k += 1;
    }
    k = 0;
    'lengths: while k < 29 {
        codes[MATCHES + 32 + k] = marked(near, near_codes, 257 + k);
        codes[EXTRAS + 32 + k] = length_extra(k) as u16;
        k += 1;
    }
}
