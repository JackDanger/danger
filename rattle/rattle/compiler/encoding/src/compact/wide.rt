// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The same for 64 bits.

ghost { from Rattle.encoding.specs.Format use Reads, Writes };
ghost { from Rattle.encoding.specs.Primitives use compact };
ghost { from RattleLemmas.Results use result_ok };
ghost { from RattleLemmas.Widths use w64 };

use super::LONG;
use crate::{DecodeError, DecodeErrorKind, Decoder, Encode, Encoder};

#[inline]
pub fn encode(number: u64, out: &mut Encoder)
    ensures { Writes (compact w64) number out.old out.new }
{
    if number < LONG as u64 {
        (number as u8).encode(out);
    } else {
        LONG.encode(out);
        number.encode(out);
    }
}

#[inline]
pub fn decode(input: &mut Decoder<'_>) -> Result<u64, DecodeError>
    ensures { Reads (compact w64) (result_ok result) input.old input.new }
{
    let first = u8::decode(input)?;
    if first < LONG {
        return Ok(first as u64);
    }
    let number = u64::decode(input)?;
    if number < LONG as u64 {
        return Err(input.error(DecodeErrorKind::InvalidValue));
    }
    Ok(number)
}
