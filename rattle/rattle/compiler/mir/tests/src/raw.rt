// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An item's bytes, as a file holds them.

ghost { from Rattle.mir_tests.specs.Formats.Raw use format as format_of_Raw };

use encoding::{DecodeError, Decoder, Encode, Encoder};
use std::marker::Model;

#[derive(Drop)]
pub struct Raw {
    bytes: Vec<u8>,
}

impl Model for Raw {
    ghost { from Rattle.base.specs.Text use Bytes };

    ghost Value = { Bytes };

    ghost Raw = {
        λ bytes. bytes
    };
}

impl Raw {
    pub fn new(bytes: &[u8]) -> Self {
        Raw {
            bytes: bytes.to_vec(),
        }
    }

    pub fn into_bytes(self) -> Vec<u8> {
        let Raw { bytes } = self;
        bytes
    }
}

impl Encode for Raw {
    ghost format = { format_of_Raw };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        out.write_bytes(&self.bytes);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        Ok(Raw {
            bytes: input.read_bytes()?.to_vec(),
        })
    }
}
