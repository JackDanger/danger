// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a function or a static holds.

ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };
ghost { from Rattle.object.specs.Formats.Contents use format as format_of_Contents };
ghost { from Rattle.object.specs.Formats.ContentsData use format as format_of_Data };
ghost { from Rattle.object.specs.Formats.ContentsPointer use format as format_of_Pointer };

use crate::{Code, Relocation, Rope, Symbol};
use encoding::{DecodeError, DecodeErrorKind, Decoder, Encode, Encoder};
use std::marker::Model;

#[derive(Drop)]
pub enum Contents {
    Code(Code),
    /// A static that the program never writes.
    Constant(Data),
    Variable(Data),
    /// A variable of this size and alignment that starts as zeros, and takes no room on disk.
    Zeroed(u64, u64),
    /// Like `Zeroed`, but each thread has its own.
    ThreadLocal(u64, u64),
    /// Like `Zeroed`, but for slots that the tables' runtime fills. The linker keeps all of these together.
    Cache(u64, u64),
}

impl Contents {
    ghost { from Rattle.object.specs.Contents use align_of, pointers_of, relocations_of, size_of };

    #[inline]
    pub fn size(&self) -> usize
        ensures { result ≡ size_of self.now }
    {
        match self {
            Contents::Code(code) => code.bytes().len(),
            Contents::Constant(value) | Contents::Variable(value) => value.bytes().len(),
            Contents::Zeroed(size, _) | Contents::ThreadLocal(size, _) | Contents::Cache(size, _) =>
                *size as usize,
        }
    }

    #[inline]
    pub fn align(&self) -> u64
        ensures { result ≡ align_of self.now }
    {
        match self {
            Contents::Code(_) => 1,
            Contents::Constant(value) | Contents::Variable(value) => value.align(),
            Contents::Zeroed(_, align)
            | Contents::ThreadLocal(_, align)
            | Contents::Cache(_, align) => *align,
        }
    }

    #[inline]
    pub fn relocations(&self) -> &[Relocation<Symbol>]
        ensures { result.now ≡ relocations_of self.now }
    {
        match self {
            Contents::Code(code) => code.relocations(),
            _ => &[],
        }
    }

    #[inline]
    pub fn pointers(&self) -> &[Pointer]
        ensures { result.now ≡ pointers_of self.now }
    {
        match self {
            Contents::Constant(value) | Contents::Variable(value) => value.pointers(),
            _ => &[],
        }
    }
}

impl Clone for Contents {
    ghost { from Rattle.core.specs.Traits.Clone use always };

    ghost is_clone = { λ original clone. clone ≡ original };
    ghost exact = { always };

    fn clone(&self) -> Self {
        match self {
            Contents::Code(code) => Contents::Code(code.clone()),
            Contents::Constant(value) => Contents::Constant(value.clone()),
            Contents::Variable(value) => Contents::Variable(value.clone()),
            Contents::Zeroed(size, align) => Contents::Zeroed(*size, *align),
            Contents::ThreadLocal(size, align) => Contents::ThreadLocal(*size, *align),
            Contents::Cache(size, align) => Contents::Cache(*size, *align),
        }
    }
}

impl Encode for Contents {
    ghost format = { format_of_Contents };

    fn encode(&self, out: &mut Encoder) {
        match self {
            Contents::Code(code) => {
                0u8.encode(out);
                code.encode(out);
            }
            Contents::Constant(value) => {
                1u8.encode(out);
                value.encode(out);
            }
            Contents::Variable(value) => {
                2u8.encode(out);
                value.encode(out);
            }
            Contents::Zeroed(size, align) => {
                3u8.encode(out);
                size.encode(out);
                align.encode(out);
            }
            Contents::ThreadLocal(size, align) => {
                4u8.encode(out);
                size.encode(out);
                align.encode(out);
            }
            Contents::Cache(size, align) => {
                5u8.encode(out);
                size.encode(out);
                align.encode(out);
            }
        }
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        match u8::decode(input)? {
            0 => Ok(Contents::Code(Code::decode(input)?)),
            1 => Ok(Contents::Constant(Data::decode(input)?)),
            2 => Ok(Contents::Variable(Data::decode(input)?)),
            3 => Ok(Contents::Zeroed(u64::decode(input)?, u64::decode(input)?)),
            4 => Ok(Contents::ThreadLocal(u64::decode(input)?, u64::decode(input)?)),
            5 => Ok(Contents::Cache(u64::decode(input)?, u64::decode(input)?)),
            _ => Err(input.error(DecodeErrorKind::InvalidValue)),
        }
    }
}

/// A static's initial value.
#[derive(Drop)]
pub struct Data {
    bytes: Rope,
    pointers: Vec<Pointer>,
    align: u64,
}

impl Model for Data {
    ghost { use Rattle.object.specs.Data as spec };

    ghost Value = { spec.Data };

    ghost Data = {
        λ bytes pointers align. record { bytes = bytes; pointers = pointers; align = align }
    };
}

impl Data {
    pub fn new(bytes: Vec<u8>, pointers: Vec<Pointer>, align: u64) -> Self
        ensures {
            result ≡ record { bytes = bytes; pointers = pointers; align = align }
        }
    {
        Data::from_rope(Rope::from_vec(bytes), pointers, align)
    }

    pub fn from_rope(bytes: Rope, pointers: Vec<Pointer>, align: u64) -> Self
        ensures { result ≡ record { bytes = bytes; pointers = pointers; align = align } }
    {
        Data {
            bytes,
            pointers,
            align,
        }
    }

    #[inline]
    pub fn bytes(&self) -> &Rope
        ensures { result.now ≡ self.now.bytes }
    {
        &self.bytes
    }

    #[inline]
    pub fn pointers(&self) -> &[Pointer]
        ensures { result.now ≡ self.now.pointers }
    {
        &self.pointers
    }

    #[inline]
    pub fn align(&self) -> u64
        ensures { result ≡ self.now.align }
    {
        self.align
    }
}

impl Clone for Data {
    ghost { from Rattle.core.specs.Traits.Clone use always };

    ghost is_clone = { λ original clone. clone ≡ original };
    ghost exact = { always };

    fn clone(&self) -> Self {
        Data {
            bytes: self.bytes.clone(),
            pointers: self.pointers.clone(),
            align: self.align,
        }
    }
}

impl Encode for Data {
    ghost format = { format_of_Data };

    fn encode(&self, out: &mut Encoder) {
        self.bytes().encode(out);
        out.write_list(self.pointers());
        self.align().encode(out);
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let bytes = Rope::decode(input)?;
        let pointers = input.read_list()?;
        let align = u64::decode(input)?;
        Ok(Data::from_rope(bytes, pointers, align))
    }
}

/// Eight bytes of a static that are to hold the address of `target`, plus `addend`.
#[derive(Clone, Copy)]
pub struct Pointer {
    offset: u64,
    target: Symbol,
    addend: u64,
}

impl Pointer {
    pub fn new(offset: u64, target: Symbol, addend: u64) -> Self
        ensures { result ≡ record { offset = offset; target = target; addend = addend } }
    {
        Pointer {
            offset,
            target,
            addend,
        }
    }

    #[inline]
    pub fn offset(&self) -> u64
        ensures { result ≡ self.now.offset }
    {
        self.offset
    }

    #[inline]
    pub fn target(&self) -> Symbol
        ensures { result ≡ self.now.target }
    {
        self.target
    }

    #[inline]
    pub fn addend(&self) -> u64
        ensures { result ≡ self.now.addend }
    {
        self.addend
    }
}

impl Encode for Pointer {
    ghost format = { format_of_Pointer };

    fn encode(&self, out: &mut Encoder) {
        self.offset().encode(out);
        self.target().encode(out);
        self.addend().encode(out);
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let offset = u64::decode(input)?;
        let target = Symbol::decode(input)?;
        let addend = u64::decode(input)?;
        Ok(Pointer::new(offset, target, addend))
    }
}
