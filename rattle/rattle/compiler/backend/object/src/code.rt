// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Machine code before linking. A recipe has this form too, since it holds distances.

ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };
ghost { use Rattle.object.specs.Code as spec };
ghost { from Rattle.object.specs.Code use AreInside, are_inside };
ghost { from Rattle.object.specs.Formats.Code use format as format_of_Code };

use crate::{Relocation, Symbol};
use encoding::{DecodeError, DecodeErrorKind, Decoder, Encode, Encoder};
use std::marker::Model;

/// Code that can be loaded at any address, once its relocations are filled in.
#[derive(Drop)]
pub struct Code {
    bytes: Vec<u8>,
    relocations: Vec<Relocation<Symbol>>,
    ghost invariant: {
        AreInside relocations (length bytes)
    },
}

impl Model for Code {
    ghost Value = { spec.Code };

    ghost Code = {
        λ bytes relocations. record { bytes = bytes; relocations = relocations }
    };
}

impl Code {
    pub fn new(mut bytes: Vec<u8>, mut relocations: Vec<Relocation<Symbol>>) -> Code
        requires { AreInside relocations (length bytes) }
        ensures { result ≡ record { bytes = bytes; relocations = relocations } }
    {
        bytes.shrink_to_fit();
        relocations.shrink_to_fit();

        Code { bytes, relocations }
    }

    /// Like `new`, but it gives `None` if a relocation lies outside the bytes.
    pub fn checked(bytes: &[u8], relocations: Vec<Relocation<Symbol>>) -> Option<Code>
        ensures inside {
            are_inside relocations (length bytes.now) ≡ true
            → result ≡ Some (record { bytes = bytes.now; relocations = relocations })
        }
        ensures outside { are_inside relocations (length bytes.now) ≡ false → result ≡ None }
    {
        if !all_inside(&relocations, bytes.len()) {
            return None;
        }

        let mut owned = Vec::new();
        owned.extend_from_slice(bytes);
        Some(Code::new(owned, relocations))
    }

    pub fn bytes(&self) -> &[u8]
        ensures { result.now ≡ self.now.bytes }
    {
        &self.bytes
    }

    pub fn relocations(&self) -> &[Relocation<Symbol>]
        ensures value { result.now ≡ self.now.relocations }
        ensures are_inside { AreInside self.now.relocations (length self.now.bytes) }
    {
        &self.relocations
    }
}

impl Clone for Code {
    ghost { from Rattle.core.specs.Traits.Clone use always };

    ghost is_clone = { λ source clone. clone ≡ source };
    ghost exact = { always };

    fn clone(&self) -> Self {
        Code {
            bytes: self.bytes.clone(),
            relocations: self.relocations.clone(),
        }
    }
}

impl Encode for Code {
    ghost format = { format_of_Code };

    fn encode(&self, out: &mut Encoder) {
        out.write_bytes(self.bytes());
        out.write_list(self.relocations());
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let bytes = input.read_bytes()?;
        let relocations = input.read_list()?;

        match Code::checked(bytes, relocations) {
            Some(code) => Ok(code),
            None => Err(input.error(DecodeErrorKind::InvalidValue)),
        }
    }
}

/// Whether every relocation lies within `size` bytes.
fn all_inside(relocations: &[Relocation<Symbol>], size: usize) -> bool
    ensures { result ≡ are_inside relocations.now size }
{
    for relocation in relocations {
        if relocation.end() > size as u64 {
            return false;
        }
    }

    true
}
