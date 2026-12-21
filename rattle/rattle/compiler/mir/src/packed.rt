// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Items that own their bytes. A contract sees each as the item that it holds.
//!
//! Their bytes have been checked, so reading them can't fail.

ghost {
  from Rattle.mir.specs.Formats.PackedPackedDeclaration use format as format_of_PackedDeclaration
};
ghost { from Rattle.mir.specs.Formats.PackedPackedFunction use format as format_of_PackedFunction };
ghost { use Rattle.mir.specs.Internal.Grammar };
ghost { from Rattle.mir.specs.Internal.Parser use parse };
ghost { use Rattle.mir.specs.Internal.Shapes };
ghost { from Rattle.mir.specs.Internal.Sound use Accepts };
ghost { from Rattle.mir.specs.Stored use declaration_in, function_in };
ghost { from Rattle.mir.specs.Types.Items.ItemDeclaration use Declaration };
ghost { from Rattle.mir.specs.Types.Items.ItemFunction use Function };
ghost { from Rattle.mir.types use item-Entry as Entry_variants_ };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::body::Body;
use crate::bytes::{Reader, Writer};
use crate::item::{Declaration, Entry, Function};
use crate::pack::Pack;
use crate::pending::is_accepted;
use encoding::{DecodeError, DecodeErrorKind, Decoder, Encode, Encoder};
use std::marker::Model;

#[derive(Drop)]
pub struct PackedFunction {
    bytes: Vec<u8>,
    ghost invariant: {
        Accepts Shapes.function bytes
    },
}

impl Model for PackedFunction {
    ghost Value = { Function };

    ghost PackedFunction = {
        λ bytes. parse Grammar.function bytes
    };
}

impl PackedFunction {
    pub fn new(function: &Function<'_>) -> Self
        ensures { result ≡ function.now }
    {
        let mut out = Writer::with_capacity(likely_size(function));
        function.write(&mut out);
        PackedFunction {
            bytes: out.into_bytes(),
        }
    }

    /// The same function with another body, which it enters at the start.
    pub fn restarted(function: &Function<'_>, body: &Body<'_>) -> Self
        ensures { result ≡ record function.now { entry = Entry_variants_.Start; body = body.now } }
    {
        let room = likely_size(function).saturating_add(body.byte_len());
        let mut out = Writer::with_capacity(room);
        function.generics.write(&mut out);
        function.parameters.write(&mut out);
        function.result.write(&mut out);
        function.variables.write(&mut out);
        Entry::Start.write(&mut out);
        body.write(&mut out);
        PackedFunction {
            bytes: out.into_bytes(),
        }
    }

    pub(crate) fn checked(bytes: &[u8]) -> Option<Self>
        ensures { result ≡ function_in bytes.now }
    {
        if !is_accepted::<Function<'_>>(bytes) {
            return None;
        }
        Some(PackedFunction {
            bytes: bytes.to_vec(),
        })
    }

    pub fn get(&self) -> Function<'_>
        ensures { result ≡ self.now }
    {
        Function::read(&mut Reader::new(&self.bytes))
    }

    /// Compares the bytes.
    pub fn is_same(&self, other: &Self) -> bool
        ensures { IsTrue result → self.now ≡ other.now }
    {
        self.bytes == other.bytes
    }
}

impl Clone for PackedFunction {
    ghost { from Rattle.core.specs.Traits.Clone use always };

    ghost is_clone = { λ source clone. clone ≡ source };
    ghost exact = { always };

    fn clone(&self) -> Self {
        PackedFunction {
            bytes: self.bytes.clone(),
        }
    }
}

impl Encode for PackedFunction {
    ghost { use Rattle.mir.specs.Internal.Grammar as Grammar };
    ghost { use Rattle.mir.specs.Internal.Shapes as Shapes };

    ghost format = { format_of_PackedFunction };

    fn encode(&self, out: &mut Encoder) {
        out.write_bytes(&self.bytes);
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        match PackedFunction::checked(input.read_bytes()?) {
            Some(packed) => Ok(packed),
            None => Err(input.error(DecodeErrorKind::InvalidValue)),
        }
    }
}

#[derive(Drop)]
pub struct PackedDeclaration {
    bytes: Vec<u8>,
    ghost invariant: {
        Accepts Shapes.declaration bytes
    },
}

impl Model for PackedDeclaration {
    ghost Value = { Declaration };

    ghost PackedDeclaration = {
        λ bytes. parse Grammar.declaration bytes
    };
}

impl PackedDeclaration {
    pub fn new(declaration: &Declaration<'_>) -> Self
        ensures { result ≡ declaration.now }
    {
        let mut out = Writer::with_capacity(LIKELY_DECLARATION_SIZE);
        declaration.write(&mut out);
        PackedDeclaration {
            bytes: out.into_bytes(),
        }
    }

    pub(crate) fn checked(bytes: &[u8]) -> Option<Self>
        ensures { result ≡ declaration_in bytes.now }
    {
        if !is_accepted::<Declaration<'_>>(bytes) {
            return None;
        }
        Some(PackedDeclaration {
            bytes: bytes.to_vec(),
        })
    }

    pub fn get(&self) -> Declaration<'_>
        ensures { result ≡ self.now }
    {
        Declaration::read(&mut Reader::new(&self.bytes))
    }

    /// Compares the bytes.
    pub fn is_same(&self, other: &Self) -> bool
        ensures { IsTrue result → self.now ≡ other.now }
    {
        self.bytes == other.bytes
    }
}

impl Clone for PackedDeclaration {
    ghost { from Rattle.core.specs.Traits.Clone use always };

    ghost is_clone = { λ source clone. clone ≡ source };
    ghost exact = { always };

    fn clone(&self) -> Self {
        PackedDeclaration {
            bytes: self.bytes.clone(),
        }
    }
}

impl Encode for PackedDeclaration {
    ghost { use Rattle.mir.specs.Internal.Grammar as Grammar };
    ghost { use Rattle.mir.specs.Internal.Shapes as Shapes };

    ghost format = { format_of_PackedDeclaration };

    fn encode(&self, out: &mut Encoder) {
        out.write_bytes(&self.bytes);
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        match PackedDeclaration::checked(input.read_bytes()?) {
            Some(packed) => Ok(packed),
            None => Err(input.error(DecodeErrorKind::InvalidValue)),
        }
    }
}

/// Enough bytes for most declarations, so that packing one allocates once.
const LIKELY_DECLARATION_SIZE: usize = 128;

/// Enough bytes for most functions, so that packing one allocates once. The numbers are the sizes
/// of a typical `Ty` and term, and the function's fixed parts.
fn likely_size(function: &Function<'_>) -> usize {
    let locals = function
        .parameters
        .len()
        .saturating_add(function.variables.len());
    let types = locals
        .saturating_mul(2)
        .saturating_add(function.generics.terms.len().saturating_mul(16));
    function
        .body
        .byte_len()
        .saturating_add(types)
        .saturating_add(48)
}
