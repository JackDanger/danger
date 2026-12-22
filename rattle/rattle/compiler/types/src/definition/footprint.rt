// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What other crates may know of the layout of a type that has private fields.

ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };
ghost {
  from Rattle.types.specs.Formats.Definitions.DefinitionFootprint use format as format_of_Footprint
};

use encoding::{DecodeError, Decoder, Encode, Encoder};

/// It only guides the order of a holder's fields, so a wrong one can't break a program.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Footprint {
    pub size: u32,
    pub align: u32,
    pub niche_offset: u32,
    pub niche_size: u32,
    pub niche_count: u32,
}

impl Encode for Footprint {
    ghost format = { format_of_Footprint };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.size.encode(out);
        self.align.encode(out);
        self.niche_offset.encode(out);
        self.niche_size.encode(out);
        self.niche_count.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        Ok(Footprint {
            size: u32::decode(input)?,
            align: u32::decode(input)?,
            niche_offset: u32::decode(input)?,
            niche_size: u32::decode(input)?,
            niche_count: u32::decode(input)?,
        })
    }
}
