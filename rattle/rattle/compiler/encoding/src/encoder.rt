// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.base.specs.Text use Bytes };
ghost { from Rattle.encoding.specs.Format use Writes };
ghost {
  from Rattle.encoding.specs.Primitives use
    byte_string, compact, list_of, long_byte_string, raw_bytes, short_byte_string, text as text_
};
ghost { from RattleLemmas.Widths use w32 };

use crate::{Encode, compact};
use base::checked::to_u32;
use std::marker::Model;

/// The bytes that have been written so far.
#[derive(Drop)]
pub struct Encoder {
    bytes: Vec<u8>,
}

impl Model for Encoder {
    ghost Value = { Bytes };

    ghost Encoder = {
        λ bytes. bytes
    };
}

impl Encoder {
    pub(crate) fn new() -> Self
        ensures { result ≡ [] }
    {
        // This holds a typical item's interface without growing.
        Encoder {
            bytes: Vec::with_capacity(192),
        }
    }

    pub(crate) fn with_room(room: usize) -> Self
        ensures { result ≡ [] }
    {
        Encoder {
            bytes: Vec::with_capacity(room),
        }
    }

    pub(crate) fn into_bytes(self) -> Vec<u8>
        ensures { result ≡ self }
    {
        let Encoder { bytes } = self;
        bytes
    }

    #[inline]
    pub(crate) fn write_raw(&mut self, bytes: &[u8])
        ensures { Writes (raw_bytes (length bytes.now)) bytes.now self.old self.new }
    {
        self.bytes.extend_from_slice(bytes);
    }

    #[inline]
    pub(crate) fn write_byte(&mut self, byte: u8)
        ensures { Writes (raw_bytes 1) [ byte ] self.old self.new }
    {
        self.bytes.push(byte);
    }

    fn write_len(&mut self, len: usize)
        ensures { Writes (compact w32) len self.old self.new }
    {
        compact::encode(to_u32(len), self);
    }

    #[inline(always)]
    pub fn write_bytes(&mut self, bytes: &[u8])
        ensures { Writes byte_string bytes.now self.old self.new }
    {
        to_u32(bytes.len()).encode(self);
        self.write_raw(bytes);
    }

    fn write_short_bytes(&mut self, bytes: &[u8])
        ensures { Writes short_byte_string bytes.now self.old self.new }
    {
        self.write_len(bytes.len());
        self.write_raw(bytes);
    }

    /// For bytes that may exceed `MAX_IDS`.
    pub fn write_long_bytes(&mut self, bytes: &[u8])
        ensures { Writes long_byte_string bytes.now self.old self.new }
    {
        (bytes.len() as u64).encode(self);
        self.write_raw(bytes);
    }

    pub fn write_str(&mut self, string: &str)
        ensures { Writes text_ string.now self.old self.new }
    {
        self.write_short_bytes(string.as_bytes());
    }

    pub fn write_list<T: Encode>(&mut self, items: &[T])
        ensures { Writes (list_of T-Encode.format) items.now self.old self.new }
    {
        self.write_len(items.len());
        for item in items {
            item.encode(self);
        }
    }
}
