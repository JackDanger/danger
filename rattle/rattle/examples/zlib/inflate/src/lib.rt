// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A decoder of deflate streams.

#![total]

mod header;
mod symbols;
mod table;
mod tables;

use common::{Bits, Error, stored};
use tables::Tables;

/// It makes the tables for each kind of block when it first needs them.
fn block(
    kind: u64,
    fixed: &mut Option<Tables>,
    own: &mut Option<Tables>,
    input: &[u8],
    bits: Bits,
    window: &mut [u8],
    end: usize,
) -> Result<(Bits, usize), Error>
    requires kind { kind < 4 }
    requires kept { specs.BothKept fixed.old own.old }
    requires reads { specs.Reads input.now bits 0 }
    requires end { end ≤ length window.old }
    ensures kept { specs.BothKept fixed.new own.new }
    ensures gives {
        specs.Gives (specs.block kind (specs.unread input.now bits) (take end window.old)) input.now window.new result
    }
{
    if kind == 0 {
        return stored(input, bits, window, end);
    }
    if kind == 1 {
        let tables = fixed.get_or_insert_with(
            ||
                ensures { specs.IsFixed result }
            { Tables::fixed(input.len()) },
        );
        return symbols::symbols(tables, input, bits, window, end);
    }
    if kind != 2 {
        return Err(Error::Invalid);
    }
    let tables = own.get_or_insert_with(
        ||
            ensures { specs.Kept result }
        { Tables::new(input.len()) },
    );
    let Some(bits) = header::header(input, bits, tables) else {
        return Err(Error::Invalid)
    };
    symbols::symbols(tables, input, bits, window, end)
}

fn decode(input: &[u8], window: &mut [u8]) -> Result<(Bits, usize), Error>
    ensures { specs.Gives (specs.stream (specs.bits input.now) []) input.now window.new result }
{
    let (mut fixed, mut own, mut end) = (None, None, 0);
    let mut bits = Bits {
        word: 0,
        count: 0,
        next: 0,
    };
    'blocks: loop {
        bits = bits.fill(input);
        if bits.count < 3 {
            return Err(Error::Invalid);
        }
        let head = bits.word & 7;
        (bits, end) = block(
            head >> 1,
            &mut fixed,
            &mut own,
            input,
            bits.skip(3),
            window,
            end,
        )?;
        if head & 1 == 1 {
            return Ok((bits, end));
        }
    }
}

/// Decodes the stream that `input` starts with. It gives how many bytes it wrote, and how many the stream took.
/// It may change the rest of `out`.
pub fn inflate(input: &[u8], out: &mut [u8]) -> Result<(usize, usize), Error>
    ensures { specs.Inflates input.now out.new result }
{
    let (bits, end) = decode(input, out)?;
    Ok((end, bits.byte()))
}
