// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The foreign functions that go with a crate's MIR in a file.

ghost { from Rattle.base.specs.Text use Text };
ghost { from Rattle.mir_library.specs.Formats.Foreign use format as format_of_Foreign };

use base::Name;
use encoding::{DecodeError, Decoder, Encode, Encoder};
use std::marker::Model;

#[derive(Drop)]
pub struct Foreign {
    names: Vec<Name>,
}

impl Model for Foreign {
    ghost Value = { List Text };

    ghost Foreign = {
        λ names. names
    };
}

impl Foreign {
    #[total]
    pub fn new(names: Vec<Name>) -> Self
        ensures { result ≡ names }
    {
        Foreign { names }
    }

    #[total]
    pub fn names(&self) -> &[Name]
        ensures { result.now ≡ self.now }
    {
        &self.names
    }
}

impl Encode for Foreign {
    ghost format = { format_of_Foreign };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        out.write_list(self.names());
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let names = input.read_list()?;
        Ok(Foreign::new(names))
    }
}
