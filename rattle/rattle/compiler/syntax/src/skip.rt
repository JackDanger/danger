// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Skips 32 bytes at a time, for the two scans that read a whole file.

ghost { from Rattle.syntax.specs.Internal.Skips use Skips, stops_at };
ghost { from RattleLemmas.Lists use prefix_length as prefix_len };

use std::simd::prelude::*;

/// The bytes that a scan has to look at.
#[derive(Clone, Copy)]
pub(crate) enum Stop {
    /// A brace, a quote, a slash or a hash.
    Delimiter,
    /// Anything but a line feed or printable ASCII.
    Unusual,
}

/// Skips to the next stop. In the text's last 32 bytes it may end before that.
#[inline(always)]
pub(crate) fn toward(stop: Stop, text: &[u8], start: usize) -> usize
    requires { start < length text.now }
    ensures { Skips stop text.now start result }
{
    let mut end = start;
    while text.len() - end > 32 {
        let len = run_len(stop, text, end);
        if len < 32 {
            return end + len;
        }
        end += 32;
    }
    end
}

/// How many of the 32 bytes at `start` come before a stop.
#[inline(always)]
fn run_len(stop: Stop, text: &[u8], start: usize) -> usize
    requires { start + 32 ≤ length text.now }
    ensures {
        result ≡ prefix_len (λ byte. not (stops_at stop byte)) (take 32 (drop start text.now))
    }
{
    let bytes = u8x32::from_slice(&text[start..]);
    let stops = match stop {
        Stop::Delimiter => {
            let braces = bytes.simd_eq(u8x32::splat(b'{')) | bytes.simd_eq(u8x32::splat(b'}'));
            let quotes = bytes.simd_eq(u8x32::splat(b'"')) | bytes.simd_eq(u8x32::splat(b'\''));
            let others = bytes.simd_eq(u8x32::splat(b'/')) | bytes.simd_eq(u8x32::splat(b'#'));
            braces | quotes | others
        }
        Stop::Unusual => {
            let controls = bytes.simd_lt(u8x32::splat(b' ')) & bytes.simd_ne(u8x32::splat(b'\n'));
            controls | u8x32::splat(b'~').simd_lt(bytes)
        }
    };
    stops.first_set().unwrap_or(32)
}
