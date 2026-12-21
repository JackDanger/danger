// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Items as a file holds them. Most of a dependency's are never read, so only loading one checks it.

ghost { from Rattle.base.specs.Text use Bytes };
ghost {
  from Rattle.mir.specs.Formats.StoredStoredDeclaration use format as format_of_StoredDeclaration
};
ghost { from Rattle.mir.specs.Formats.StoredStoredFunction use format as format_of_StoredFunction };
ghost { from Rattle.mir.specs.Stored use declaration_in, function_in };
ghost { from RattleLemmas.Results use result_ok };

use crate::{PackedDeclaration, PackedFunction};
use encoding::{DecodeError, Decoder, Encode, Encoder, SharedBytes};
use std::marker::Model;

/// The bytes hold no item.
#[derive(Clone, Copy, Debug)]
pub struct Damaged;

#[derive(Drop)]
pub struct StoredFunction {
    bytes: SharedBytes,
}

impl Model for StoredFunction {
    ghost Value = { Bytes };

    ghost StoredFunction = {
        λ bytes. bytes
    };
}

impl StoredFunction {
    /// Checks the bytes each time.
    pub fn load(&self) -> Result<PackedFunction, Damaged>
        ensures { result_ok result ≡ function_in self.now }
    {
        match PackedFunction::checked(self.bytes.as_slice()) {
            Some(packed) => Ok(packed),
            None => Err(Damaged),
        }
    }
}

impl Encode for StoredFunction {
    ghost format = { format_of_StoredFunction };

    fn encode(&self, out: &mut Encoder) {
        self.bytes.encode(out);
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        Ok(StoredFunction {
            bytes: SharedBytes::decode(input)?,
        })
    }
}

#[derive(Drop)]
pub struct StoredDeclaration {
    bytes: SharedBytes,
}

impl Model for StoredDeclaration {
    ghost Value = { Bytes };

    ghost StoredDeclaration = {
        λ bytes. bytes
    };
}

impl StoredDeclaration {
    /// Checks the bytes each time.
    pub fn load(&self) -> Result<PackedDeclaration, Damaged>
        ensures { result_ok result ≡ declaration_in self.now }
    {
        match PackedDeclaration::checked(self.bytes.as_slice()) {
            Some(packed) => Ok(packed),
            None => Err(Damaged),
        }
    }
}

impl Encode for StoredDeclaration {
    ghost format = { format_of_StoredDeclaration };

    fn encode(&self, out: &mut Encoder) {
        self.bytes.encode(out);
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        Ok(StoredDeclaration {
            bytes: SharedBytes::decode(input)?,
        })
    }
}
