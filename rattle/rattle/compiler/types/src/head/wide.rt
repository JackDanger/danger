// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bits of a constant that may need more than 64.

ghost { from Rattle.types.specs.Formats.Heads.HeadWideWideBits use format as format_of_WideBits };

use encoding::{DecodeError, Decoder, Encode, Encoder};

const WORD: u128 = 1 << 64;

/// A `u128` that is aligned as a word is, so that the enums that hold one don't grow.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WideBits {
    high: u64,
    low: u64,
}

impl WideBits {
    pub fn new(bits: u128) -> Self {
        WideBits {
            high: (bits / WORD) as u64,
            low: (bits % WORD) as u64,
        }
    }

    pub fn get(self) -> u128
        ensures { result ≡ 2 ^ 64 * self.high + self.low }
    {
        WORD * self.high as u128 + self.low as u128
    }

    #[inline]
    pub fn narrow(self) -> Option<u64> {
        if self.high == 0 { Some(self.low) } else { None }
    }
}

impl Encode for WideBits {
    ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };

    ghost format = { format_of_WideBits };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.high.encode(out);
        self.low.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let high = u64::decode(input)?;
        let low = u64::decode(input)?;
        Ok(WideBits { high, low })
    }
}
