// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writing and reading bytes.

ghost {
  from Rattle.mir.specs.Internal.Parser use Bytes, Reads, Writes, byte, counted_bytes, take_bytes
};
ghost { use Rattle.mir.specs.Internal.Shape };
ghost { from Rattle.mir.specs.Internal.Shape use has_bytes, has_counted };
ghost { from Rattle.mir.specs.Internal.Sound use Spells };
ghost { from RattleLanguage.Options use is_some };
ghost { from RattleLemmas.Digits use to_le_bytes };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleLemmas.Widths use w32 };

use base::checked::to_u32;
use limits::COPIED_MIR_BYTES;
use std::marker::Model;

#[derive(Drop)]
pub struct Writer {
    bytes: Vec<u8>,
    /// The bytes before this are room for `prepend`.
    start: usize,
    ghost invariant: {
        start ≤ length bytes
    },
}

impl Model for Writer {
    ghost Value = { Bytes };

    ghost Writer = {
        λ bytes start. drop start bytes
    };
}

impl Writer {
    #[inline]
    pub(crate) fn new() -> Self
        ensures { result ≡ [] }
    {
        Writer {
            bytes: Vec::new(),
            start: 0,
        }
    }

    pub(crate) fn with_capacity(capacity: usize) -> Self
        ensures { result ≡ [] }
    {
        Writer {
            bytes: Vec::with_capacity(capacity),
            start: 0,
        }
    }

    #[inline]
    pub(crate) fn as_bytes(&self) -> &[u8]
        ensures { result.now ≡ self.now }
    {
        &self.bytes[self.start..]
    }

    pub(crate) fn into_bytes(self) -> Vec<u8>
        ensures { result ≡ self }
    {
        let Writer { mut bytes, start } = self;
        if start == 0 {
            return bytes;
        }
        bytes.split_off(start)
    }

    #[inline]
    pub(crate) fn clear(&mut self)
        ensures { self.new ≡ [] }
    {
        self.start = 0;
        self.bytes.clear();
    }

    #[inline(always)]
    pub(crate) fn append(&mut self, bytes: &[u8])
        ensures { self.new ≡ self.old ++ bytes.now }
    {
        self.bytes.extend_from_slice(bytes);
    }

    #[inline(always)]
    pub(crate) fn write_byte(&mut self, value: u8)
        ensures { Writes byte value self.old self.new }
    {
        self.bytes.push(value);
    }

    /// Writes the number of bytes, and then the bytes.
    #[inline(always)]
    pub(crate) fn write_counted(&mut self, bytes: &[u8])
        ensures value { Writes counted_bytes bytes.now self.old self.new }
        ensures shape { Spells Shape.counted_bytes self.old self.new }
    {
        self.append(&to_u32(bytes.len()).to_le_bytes());
        self.append(bytes);
    }

    /// The same, for bytes that it moves.
    #[inline]
    pub(crate) fn move_counted(&mut self, bytes: &mut Writer)
        ensures value { Writes counted_bytes bytes.old self.old self.new }
        ensures shape { Spells Shape.counted_bytes self.old self.new }
        ensures empties { bytes.new ≡ [] }
    {
        self.append(&to_u32(bytes.as_bytes().len()).to_le_bytes());
        self.move_in(bytes);
    }

    /// Copies the shorter of the two if `later` is long, so nested bytes aren't copied at each level.
    #[inline]
    pub(crate) fn move_in(&mut self, later: &mut Writer)
        ensures appends { self.new ≡ self.old ++ later.old }
        ensures empties { later.new ≡ [] }
    {
        if later.as_bytes().len() > self.as_bytes().len().max(COPIED_MIR_BYTES) {
            later.prepend(self.as_bytes());
            std::mem::swap(self, later);
        } else {
            self.append(later.as_bytes());
        }
        later.clear();
    }

    fn prepend(&mut self, bytes: &[u8])
        requires { length bytes.now ≤ length self.old }
        ensures { self.new ≡ bytes.now ++ self.old }
    {
        if self.start < bytes.len() {
            // The first copy is the room.
            let own = &self.bytes[self.start..];
            let mut twice = Vec::with_capacity(2 * own.len());
            twice.extend_from_slice(own);
            twice.extend_from_slice(own);
            self.start = own.len();
            self.bytes = twice;
        }
        let start = self.start - bytes.len();
        self.bytes[start..self.start].copy_from_slice(bytes);
        self.start = start;
    }

    /// Overwrites the four bytes at `start` with the number of bytes after them.
    #[inline(always)]
    pub(crate) fn patch_length(&mut self, start: usize)
        requires { start + 3 < length self.old }
        ensures fits { length self.old - (start + 4) < 2 ^ 32 }
        ensures bytes {
            self.new ≡ take start self.old
              ++ to_le_bytes w32 (length self.old - (start + 4))
              ++ drop (start + 4) self.old
        }
    {
        let at = self.start + start;
        let count = to_u32(self.bytes.len() - (at + 4));
        self.bytes[at..at + 4].copy_from_slice(&count.to_le_bytes());
    }
}

/// The bytes that are still to be read.
#[derive(Drop)]
pub struct Reader<'a> {
    bytes: &'a [u8],
}

impl<'a> Model for Reader<'a> {
    ghost Value = { Bytes };

    ghost Reader = {
        λ bytes. bytes.now
    };
}

impl<'a> Reader<'a> {
    #[inline]
    pub(crate) fn new(bytes: &'a [u8]) -> Self
        ensures { result ≡ bytes.now }
    {
        Reader { bytes }
    }

    #[inline]
    pub(crate) fn rest(&self) -> &'a [u8]
        ensures { result.now ≡ self.now }
    {
        self.bytes
    }

    #[inline(always)]
    pub(crate) fn read_byte(&mut self) -> u8
        requires { IsTrue (has_bytes 1 self.old) }
        ensures { Reads byte result self.old self.new }
    {
        let Some((first, rest)) = self.bytes.split_first() else {
            unreachable!()
        };
        self.bytes = rest;
        *first
    }

    #[inline(always)]
    pub(crate) fn read_array<const N: usize>(&mut self) -> [u8; N]
        requires { IsTrue (has_bytes N self.old) }
        ensures { Reads (take_bytes N) result self.old self.new }
    {
        let Some((first, rest)) = self.bytes.split_at_checked(N) else {
            unreachable!()
        };
        self.bytes = rest;

        let mut array = [0; N];
        array.copy_from_slice(first);
        array
    }

    #[inline(always)]
    pub(crate) fn read_counted(&mut self) -> &'a [u8]
        requires { IsTrue (has_counted self.old) }
        ensures { Reads counted_bytes result.now self.old self.new }
    {
        let count = u32::from_le_bytes(self.read_array());
        let Some((first, rest)) = self.bytes.split_at_checked(count as usize) else {
            unreachable!()
        };
        self.bytes = rest;
        first
    }

    #[inline(always)]
    pub(crate) fn take_byte(&mut self) -> Option<u8>
        ensures fits { is_some result ≡ has_bytes 1 self.old }
        ensures reads { IfSome result λ it. Reads byte it self.old self.new }
        ensures shrinks { length self.new ≤ length self.old }
    {
        let (first, rest) = self.bytes.split_first()?;
        self.bytes = rest;
        Some(*first)
    }

    #[inline(always)]
    pub(crate) fn take_array<const N: usize>(&mut self) -> Option<[u8; N]>
        ensures fits { is_some result ≡ has_bytes N self.old }
        ensures reads { IfSome result λ it. Reads (take_bytes N) it self.old self.new }
        ensures shrinks { length self.new ≤ length self.old }
    {
        let (first, rest) = self.bytes.split_at_checked(N)?;
        self.bytes = rest;

        let mut array = [0; N];
        array.copy_from_slice(first);
        Some(array)
    }

    #[inline(always)]
    pub(crate) fn skip(&mut self, count: usize) -> bool
        ensures fits { result ≡ has_bytes count self.old }
        ensures rest { IsTrue result → self.new ≡ drop count self.old }
        ensures shrinks { length self.new ≤ length self.old }
    {
        let Some((_, rest)) = self.bytes.split_at_checked(count) else {
            return false;
        };
        self.bytes = rest;
        true
    }

    #[inline(always)]
    pub(crate) fn take_counted(&mut self) -> Option<&'a [u8]>
        ensures fits { is_some result ≡ has_counted self.old }
        ensures reads { IfSome result λ it. Reads counted_bytes it.now self.old self.new }
        ensures shrinks { length self.new ≤ length self.old }
    {
        let count = u32::from_le_bytes(self.take_array()?);
        let (first, rest) = self.bytes.split_at_checked(count as usize)?;
        self.bytes = rest;
        Some(first)
    }
}
