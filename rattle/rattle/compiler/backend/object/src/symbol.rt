// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The names by which code and data refer to each other.

ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };
ghost { from Rattle.object.specs.Formats.Symbol use format as format_of_Symbol };
ghost { from Rattle.object.specs.Formats.SymbolMarker use format as format_of_Marker };
ghost { from Rattle.object.specs.Formats.SymbolRuntime use format as format_of_Runtime };
ghost { from Rattle.object.specs.Symbol use startup_id };

use base::ItemId;
use encoding::{DecodeError, DecodeErrorKind, Decoder, Encode, Encoder};

/// Something that the linker gives an address.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Symbol {
    Function(ItemId),
    Static(ItemId),
    /// A thread local's place among the others. The main thread uses this copy. Another's is as far
    /// from that thread's first thread local as this is from `Marker::FirstLocal`.
    ThreadLocal(ItemId),
    Runtime(Runtime),
    Marker(Marker),
    /// How to build an item's tables at run time. This is also what defines a type or an impl.
    Recipe(ItemId),
    /// Where a call through a descriptor enters a function.
    Thunk(ItemId),
    /// The descriptor of a function with no generic arguments. A pointer to that function is 8 bytes in.
    Descriptors(ItemId),
    /// The slots of a function that isn't generic.
    Shortcut(ItemId),
}

/// What every program is linked with. Any object may use these without importing them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Runtime {
    /// Where the process starts.
    Start,
    /// Ends the process when it runs out of room.
    Overflow,
    Panic,
    MapPages,
    UnmapPages,
    RemapPages,
    Spawn,
    Wait,
    Wake,
    /// Copies bytes between ranges that may overlap.
    Copy,
    /// Sets bytes to one value.
    Fill,
    /// Orders two runs of bytes.
    Compare,
    /// Gives what is left of one float after a division by another.
    Remainder,
    /// Three words that the start code fills in: the address of the space for witness tables, its
    /// size, and the default size of a stack. Scratch bytes and that space follow them.
    Settings,
    /// The id is that of the call's name, such as `write`.
    SystemCall(ItemId),
    /// One of the routines that build tables.
    Table(u8),
    /// The constant with which the start asks Linux to ignore a signal.
    IgnoreAction,
}

/// An address that the linker itself defines.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Marker {
    LoadAddress,
    /// The list of the pointers in statics, which the runtime fills in as the process starts.
    PointersStart,
    PointersEnd,
    /// The whole pages in which thread locals are laid out.
    LocalsStart,
    LocalsEnd,
    /// Where the thread locals begin in those pages. In each thread's copy, this address is a
    /// multiple of the alignment below.
    FirstLocal,
    /// Its distance from the load address is the thread locals' largest alignment, or a page if
    /// that is more.
    LocalsAlign,
}

impl Symbol {
    ghost { from Rattle.object.specs.Symbol use key_of };

    /// A number that no other symbol has, for use in hash tables.
    #[inline(always)]
    pub fn key(self) -> u128
        ensures { result ≡ key_of self }
    {
        match self {
            Symbol::Function(id) => 16 * id.to_bits() as u128,
            Symbol::Static(id) => 16 * id.to_bits() as u128 + 1,
            Symbol::ThreadLocal(id) => 16 * id.to_bits() as u128 + 2,
            Symbol::Runtime(it) => 16 * it.number() + 3,
            Symbol::Marker(it) => 16 * it.number() as u128 + 4,
            Symbol::Recipe(id) => 16 * id.to_bits() as u128 + 5,
            Symbol::Thunk(id) => 16 * id.to_bits() as u128 + 6,
            Symbol::Descriptors(id) => 16 * id.to_bits() as u128 + 7,
            Symbol::Shortcut(id) => 16 * id.to_bits() as u128 + 8,
        }
    }
}

impl Encode for Symbol {
    ghost format = { format_of_Symbol };

    fn encode(&self, out: &mut Encoder) {
        match self {
            Symbol::Function(id) => {
                0u8.encode(out);
                id.encode(out);
            }
            Symbol::Static(id) => {
                1u8.encode(out);
                id.encode(out);
            }
            Symbol::ThreadLocal(id) => {
                2u8.encode(out);
                id.encode(out);
            }
            Symbol::Runtime(it) => {
                3u8.encode(out);
                it.encode(out);
            }
            Symbol::Marker(it) => {
                4u8.encode(out);
                it.encode(out);
            }
            Symbol::Recipe(id) => {
                5u8.encode(out);
                id.encode(out);
            }
            Symbol::Thunk(id) => {
                6u8.encode(out);
                id.encode(out);
            }
            Symbol::Descriptors(id) => {
                7u8.encode(out);
                id.encode(out);
            }
            Symbol::Shortcut(id) => {
                8u8.encode(out);
                id.encode(out);
            }
        }
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        match u8::decode(input)? {
            0 => Ok(Symbol::Function(ItemId::decode(input)?)),
            1 => Ok(Symbol::Static(ItemId::decode(input)?)),
            2 => Ok(Symbol::ThreadLocal(ItemId::decode(input)?)),
            3 => Ok(Symbol::Runtime(Runtime::decode(input)?)),
            4 => Ok(Symbol::Marker(Marker::decode(input)?)),
            5 => Ok(Symbol::Recipe(ItemId::decode(input)?)),
            6 => Ok(Symbol::Thunk(ItemId::decode(input)?)),
            7 => Ok(Symbol::Descriptors(ItemId::decode(input)?)),
            8 => Ok(Symbol::Shortcut(ItemId::decode(input)?)),
            _ => Err(input.error(DecodeErrorKind::InvalidValue)),
        }
    }
}

impl Runtime {
    ghost { from Rattle.object.specs.Symbol use runtime_number };

    fn number(self) -> u128
        ensures value { result ≡ runtime_number self }
        ensures is_small { result < 2 ^ 66 }
    {
        match self {
            Runtime::Start => 0,
            Runtime::Overflow => 1,
            Runtime::MapPages => 2,
            Runtime::UnmapPages => 3,
            Runtime::Spawn => 4,
            Runtime::Wait => 5,
            Runtime::Wake => 6,
            Runtime::Copy => 7,
            Runtime::Settings => 8,
            Runtime::SystemCall(id) => 15 + 2 * id.to_bits() as u128,
            Runtime::Table(index) => 16 + 2 * index as u128,
            Runtime::IgnoreAction => 9,
            Runtime::Panic => 10,
            Runtime::Fill => 11,
            Runtime::Compare => 12,
            Runtime::RemapPages => 13,
            Runtime::Remainder => 14,
        }
    }
}

impl Encode for Runtime {
    ghost format = { format_of_Runtime };

    fn encode(&self, out: &mut Encoder) {
        match self {
            Runtime::Start => 0u8.encode(out),
            Runtime::Overflow => 1u8.encode(out),
            Runtime::MapPages => 2u8.encode(out),
            Runtime::UnmapPages => 3u8.encode(out),
            Runtime::Spawn => 4u8.encode(out),
            Runtime::Wait => 5u8.encode(out),
            Runtime::Wake => 6u8.encode(out),
            Runtime::Copy => 7u8.encode(out),
            Runtime::Settings => 8u8.encode(out),
            Runtime::SystemCall(id) => {
                9u8.encode(out);
                id.encode(out);
            }
            Runtime::Table(index) => {
                10u8.encode(out);
                index.encode(out);
            }
            Runtime::IgnoreAction => 11u8.encode(out),
            Runtime::Panic => 12u8.encode(out),
            Runtime::Fill => 13u8.encode(out),
            Runtime::Compare => 14u8.encode(out),
            Runtime::RemapPages => 15u8.encode(out),
            Runtime::Remainder => 16u8.encode(out),
        }
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        match u8::decode(input)? {
            0 => Ok(Runtime::Start),
            1 => Ok(Runtime::Overflow),
            2 => Ok(Runtime::MapPages),
            3 => Ok(Runtime::UnmapPages),
            4 => Ok(Runtime::Spawn),
            5 => Ok(Runtime::Wait),
            6 => Ok(Runtime::Wake),
            7 => Ok(Runtime::Copy),
            8 => Ok(Runtime::Settings),
            9 => Ok(Runtime::SystemCall(ItemId::decode(input)?)),
            10 => Ok(Runtime::Table(u8::decode(input)?)),
            11 => Ok(Runtime::IgnoreAction),
            12 => Ok(Runtime::Panic),
            13 => Ok(Runtime::Fill),
            14 => Ok(Runtime::Compare),
            15 => Ok(Runtime::RemapPages),
            16 => Ok(Runtime::Remainder),
            _ => Err(input.error(DecodeErrorKind::InvalidValue)),
        }
    }
}

impl Marker {
    ghost { from Rattle.object.specs.Symbol use marker_number };

    fn number(self) -> u8
        ensures { result ≡ marker_number self }
    {
        self as u8
    }
}

impl Encode for Marker {
    ghost format = { format_of_Marker };

    fn encode(&self, out: &mut Encoder) {
        match self {
            Marker::LoadAddress => 0u8.encode(out),
            Marker::PointersStart => 1u8.encode(out),
            Marker::PointersEnd => 2u8.encode(out),
            Marker::LocalsStart => 3u8.encode(out),
            Marker::LocalsEnd => 4u8.encode(out),
            Marker::FirstLocal => 5u8.encode(out),
            Marker::LocalsAlign => 6u8.encode(out),
        }
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        match u8::decode(input)? {
            0 => Ok(Marker::LoadAddress),
            1 => Ok(Marker::PointersStart),
            2 => Ok(Marker::PointersEnd),
            3 => Ok(Marker::LocalsStart),
            4 => Ok(Marker::LocalsEnd),
            5 => Ok(Marker::FirstLocal),
            6 => Ok(Marker::LocalsAlign),
            _ => Err(input.error(DecodeErrorKind::InvalidValue)),
        }
    }
}

/// The item that puts a specialized copy behind its callee's descriptor.
pub fn declaration_of_copy(copy: ItemId) -> ItemId
    ensures { result ≡ startup_id copy }
{
    copy.child("declares it")
}
