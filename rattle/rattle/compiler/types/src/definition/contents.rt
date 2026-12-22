// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What other crates may know of the values in a type that has private fields.

ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };
ghost {
  from Rattle.types.specs.Formats.Definitions.DefinitionContents use format as format_of_Contents
};

use encoding::{DecodeError, Decoder, Encode, Encoder};

/// What lies in a type's own bytes, and not behind a pointer. The flags leave out its parameters.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Contents {
    /// Whether it holds only numbers, `bool`s and raw pointers, with no destructor.
    pub is_plain: bool,
    pub may_have_cell: bool,
    /// A bit for each parameter that it holds. Any that don't fit share the last bit.
    parameters: u32,
}

impl Contents {
    pub fn empty() -> Self {
        Contents {
            is_plain: true,
            may_have_cell: false,
            parameters: 0,
        }
    }

    pub fn unknown() -> Self {
        Contents {
            is_plain: false,
            may_have_cell: true,
            parameters: 0,
        }
    }

    /// Whether it may hold a value of that parameter.
    pub fn has_parameter(self, index: usize) -> bool {
        self.parameters & bit_of(index) != 0
    }

    pub fn add_parameter(&mut self, index: usize) {
        self.parameters |= bit_of(index);
    }
}

fn bit_of(parameter: usize) -> u32 {
    1 << parameter.min(31)
}

impl Encode for Contents {
    ghost format = { format_of_Contents };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.is_plain.encode(out);
        self.may_have_cell.encode(out);
        self.parameters.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        Ok(Contents {
            is_plain: bool::decode(input)?,
            may_have_cell: bool::decode(input)?,
            parameters: u32::decode(input)?,
        })
    }
}
