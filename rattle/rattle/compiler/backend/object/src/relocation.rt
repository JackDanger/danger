// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! References from code to addresses that aren't known yet.

ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };
ghost {
  from Rattle.object.specs.Code use field_value, fill, has_near, is_close, is_near, overwrite, width
};
ghost { from Rattle.object.specs.Formats.Relocation use format as format_of_Relocation };
ghost { from Rattle.object.specs.Formats.RelocationField use format as format_of_Field };

use crate::Symbol;
use encoding::{DecodeError, DecodeErrorKind, Decoder, Encode, Encoder};

const JUMP: u32 = 0xE9;

/// Which part of the distance to its target a relocation holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Field {
    /// All of the distance from the field's end, in a call or a jump. The linker may send it through a
    /// stub, which overwrites `rax`.
    Near,
    /// A whole `lea` into this register, which ends with that distance. The linker may turn it into a
    /// jump to a stub.
    Address(u8),
    /// A `Near` with a stub this far after its end, for a target that isn't close.
    NearOrStub(u32),
    /// The same for an `Address`, counting from the end of the jump.
    AddressOrStub(u32),
    /// The low 31 bits of the distance from the field's end.
    FarLow,
    /// The rest of that distance. It starts ten bytes after the end of the `FarLow`.
    FarHigh,
    /// The low half of a 64-bit distance from the field's start.
    WordLow,
    /// The high half of that distance. It comes right after the `WordLow`.
    WordHigh,
}

impl Field {
    /// How many bytes the linker may change.
    #[inline]
    pub fn width(self) -> u32
        ensures { result ≡ width self }
    {
        match self {
            Field::Address(_) | Field::AddressOrStub(_) => 7,
            _ => 4,
        }
    }

    /// What its last four bytes hold if it is at the address `place`, unless it goes to a stub.
    #[inline]
    pub fn value(self, place: u64, target: u64) -> u32
        ensures { result ≡ field_value self place target }
    {
        let distance = target.wrapping_sub(place);

        let value = match self {
            Field::Near | Field::NearOrStub(_) => distance.wrapping_sub(4),
            Field::Address(_) | Field::AddressOrStub(_) => distance.wrapping_sub(7),
            Field::FarLow => distance.wrapping_sub(4) % (1 << 31),
            Field::FarHigh => distance.wrapping_add(10) / (1 << 31),
            Field::WordLow => distance,
            Field::WordHigh => distance.wrapping_add(4) / (1 << 32),
        };
        (value % (1 << 32)) as u32
    }
}

impl Encode for Field {
    ghost format = { format_of_Field };

    fn encode(&self, out: &mut Encoder) {
        match self {
            Field::Near => 0u8.encode(out),
            Field::FarLow => 1u8.encode(out),
            Field::FarHigh => 2u8.encode(out),
            Field::WordLow => 3u8.encode(out),
            Field::WordHigh => 4u8.encode(out),
            Field::Address(register) => {
                5u8.encode(out);
                register.encode(out);
            }
            Field::NearOrStub(gap) => {
                6u8.encode(out);
                gap.encode(out);
            }
            Field::AddressOrStub(gap) => {
                7u8.encode(out);
                gap.encode(out);
            }
        }
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        match u8::decode(input)? {
            0 => Ok(Field::Near),
            1 => Ok(Field::FarLow),
            2 => Ok(Field::FarHigh),
            3 => Ok(Field::WordLow),
            4 => Ok(Field::WordHigh),
            5 => Ok(Field::Address(u8::decode(input)?)),
            6 => Ok(Field::NearOrStub(u32::decode(input)?)),
            7 => Ok(Field::AddressOrStub(u32::decode(input)?)),
            _ => Err(input.error(DecodeErrorKind::InvalidValue)),
        }
    }
}

/// Bytes of code that depend on where a target is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Relocation<Target> {
    offset: u32,
    field: Field,
    target: Target,
}

impl<Target: Copy> Relocation<Target> {
    pub fn new(offset: u32, field: Field, target: Target) -> Self
        ensures { result ≡ record { offset = offset; field = field; target = target } }
    {
        Relocation {
            offset,
            field,
            target,
        }
    }

    pub fn offset(&self) -> u32
        ensures { result ≡ self.now.offset }
    {
        self.offset
    }

    pub fn field(&self) -> Field
        ensures { result ≡ self.now.field }
    {
        self.field
    }

    pub fn target(&self) -> Target
        ensures { result ≡ self.now.target }
    {
        self.target
    }

    #[inline]
    pub fn end(&self) -> u64
        ensures { result ≡ self.now.offset + width self.now.field }
    {
        self.offset() as u64 + self.field().width() as u64
    }

    /// Whether it only reaches a target within 2 GiB.
    pub fn is_near(&self) -> bool
        ensures { result ≡ is_near self.now.field }
    {
        matches!(self.field, Field::Near | Field::Address(_))
    }

    /// Fills in the relocation, in code that starts at the address `base`.
    #[inline(always)]
    pub fn apply(&self, bytes: &mut [u8], base: u64, target_address: u64)
        requires { self.now.offset + width self.now.field ≤ length bytes.old }
        ensures {
            bytes.new ≡ fill self.now.field self.now.offset
              (base + self.now.offset)
              target_address bytes.old
        }
    {
        let offset = self.offset();
        let place = base.wrapping_add(offset as u64);
        fill(bytes, self.field(), offset as usize, place, target_address);
    }
}

impl Encode for Relocation<Symbol> {
    ghost format = { format_of_Relocation };

    fn encode(&self, out: &mut Encoder) {
        self.offset().encode(out);
        self.field().encode(out);
        self.target().encode(out);
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let offset = u32::decode(input)?;
        let field = Field::decode(input)?;
        let target = Symbol::decode(input)?;
        Ok(Relocation::new(offset, field, target))
    }
}

pub fn has_near<Target: Copy>(relocations: &[Relocation<Target>]) -> bool
    ensures { result ≡ has_near relocations.now }
{
    let mut found = false;
    for relocation in relocations {
        found |= relocation.is_near();
    }
    found
}

#[inline(always)]
fn fill(bytes: &mut [u8], field: Field, offset: usize, place: u64, target: u64)
    requires { offset + width field ≤ length bytes.old }
    ensures { bytes.new ≡ fill field offset place target bytes.old }
{
    let value = field.value(place, target);

    match field {
        Field::Address(_) => overwrite(bytes, offset + 3, value),
        Field::NearOrStub(gap) => {
            let word = if is_close(place, 4, target) {
                value
            } else {
                gap
            };
            overwrite(bytes, offset, word);
        }
        Field::AddressOrStub(gap) => {
            if is_close(place, 7, target) {
                overwrite(bytes, offset + 3, value);
            } else {
                overwrite(bytes, offset, JUMP);
                overwrite(bytes, offset + 1, gap);
            }
        }
        _ => overwrite(bytes, offset, value),
    }
}

fn is_close(place: u64, width: u64, target: u64) -> bool
    ensures { result ≡ is_close (place + width) target }
{
    let distance = target.wrapping_sub(place).wrapping_sub(width);
    distance.wrapping_add(i32::MAX as u64) < u32::MAX as u64
}

#[inline(always)]
fn overwrite(bytes: &mut [u8], offset: usize, word: u32)
    requires { offset + 4 ≤ length bytes.old }
    ensures { bytes.new ≡ overwrite offset word bytes.old }
{
    bytes[offset..offset + 4].copy_from_slice(&word.to_le_bytes());
}
