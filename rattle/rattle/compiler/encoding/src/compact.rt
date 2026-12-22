// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Numbers that are usually small, such as lengths and positions.

ghost { from Rattle.encoding.specs.Format use Reads, Writes };
ghost { from Rattle.encoding.specs.Formats.Compact use format as format_of_Compact };
ghost { from Rattle.encoding.specs.Primitives use compact };
ghost { from RattleLemmas.Results use result_ok };
ghost { from RattleLemmas.Widths use w32 };

pub mod wide;

use crate::{DecodeError, DecodeErrorKind, Decoder, Encode, Encoder};

/// This byte comes before a number that needs a whole word.
const LONG: u8 = 255;

#[inline]
pub fn encode(number: u32, out: &mut Encoder)
    ensures { Writes (compact w32) number out.old out.new }
{
    if number < LONG as u32 {
        (number as u8).encode(out);
    } else {
        LONG.encode(out);
        number.encode(out);
    }
}

#[inline]
pub fn decode(input: &mut Decoder<'_>) -> Result<u32, DecodeError>
    ensures { Reads (compact w32) (result_ok result) input.old input.new }
{
    let first = u8::decode(input)?;
    if first < LONG {
        return Ok(first as u32);
    }
    let number = u32::decode(input)?;
    if number < LONG as u32 {
        return Err(input.error(DecodeErrorKind::InvalidValue));
    }
    Ok(number)
}

/// The same, as a part of a tuple.
#[derive(Clone, Copy)]
pub struct Compact {
    pub number: u32,
}

impl Encode for Compact {
    ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };

    ghost format = { format_of_Compact };

    #[inline]
    fn encode(&self, out: &mut Encoder) {
        encode(self.number, out);
    }

    #[inline]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        Ok(Compact {
            number: decode(input)?,
        })
    }
}
