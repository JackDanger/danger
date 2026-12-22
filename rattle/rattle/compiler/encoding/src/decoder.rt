// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.base.specs.Text use Bytes };
ghost { from Rattle.encoding.specs.Format use Reads };
ghost {
  from Rattle.encoding.specs.Primitives use
    byte_string, compact, list_of, long_byte_string, raw_bytes, short_byte_string, text as text_
};
ghost { from Rattle.std.specs.Collections.Hashed use referent as option_copied };
ghost { from RattleLemmas.Lists use slice as slice_range };
ghost { from RattleLemmas.Options use ForSome };
ghost { from RattleLemmas.Results use result_ok };
ghost { from RattleLemmas.Widths use w32 };

use crate::{DecodeError, DecodeErrorKind, Encode, SharedBytes, compact};
use std::marker::Model;
use std::sync::Arc;

/// The bytes that are left to read.
#[derive(Drop)]
pub struct Decoder<'a> {
    bytes: &'a [u8],
    initial_len: usize,
    /// The file that holds the bytes, if values may share it, and where they end.
    file: Option<&'a Arc<Vec<u8>>>,
    end: usize,
    ghost invariant: {
        ForSome file λ file.
          let all = file.now in
          (length bytes.now ≤ end)
          × (end ≤ length all)
          × (bytes.now ≡ slice_range all (end - length bytes.now) end)
    },
}

impl<'a> Model for Decoder<'a> {
    ghost Value = { Bytes };

    ghost Decoder = {
        λ bytes initial_len file end. bytes.now
    };
}

impl<'a> Decoder<'a> {
    pub fn new(bytes: &'a [u8]) -> Self
        ensures { result ≡ bytes.now }
    {
        Decoder {
            bytes,
            initial_len: bytes.len(),
            file: None,
            end: 0,
        }
    }

    pub(crate) fn sharing(file: &'a Arc<Vec<u8>>, start: usize, end: usize) -> Self
        requires { (start ≤ end) × (end ≤ length file.now) }
        ensures { result ≡ slice_range file.now start end }
    {
        Decoder {
            bytes: &file.as_slice()[start..end],
            initial_len: end - start,
            file: Some(file),
            end,
        }
    }

    pub fn len(&self) -> usize
        ensures { result ≡ length self.now }
    {
        self.bytes.len()
    }

    /// An error at the current offset.
    #[cold]
    pub fn error(&self, kind: DecodeErrorKind) -> DecodeError {
        DecodeError::new(kind, self.initial_len.saturating_sub(self.len()))
    }

    #[inline]
    fn read_raw(&mut self, len: usize) -> Result<&'a [u8], DecodeError>
        ensures { Reads (raw_bytes len) (option_copied (result_ok result)) self.old self.new }
    {
        let Some((bytes, rest)) = self.bytes.split_at_checked(len) else {
            return Err(self.error(DecodeErrorKind::UnexpectedEnd));
        };
        self.bytes = rest;
        Ok(bytes)
    }

    #[inline]
    pub(crate) fn read_array<const N: usize>(&mut self) -> Result<[u8; N], DecodeError>
        ensures { Reads (raw_bytes N) (result_ok result) self.old self.new }
    {
        let Some((bytes, rest)) = self.bytes.split_at_checked(N) else {
            return Err(self.error(DecodeErrorKind::UnexpectedEnd));
        };
        self.bytes = rest;

        let mut array = [0; N];
        array.copy_from_slice(bytes);
        Ok(array)
    }

    #[inline(always)]
    pub fn read_bytes(&mut self) -> Result<&'a [u8], DecodeError>
        ensures { Reads byte_string (option_copied (result_ok result)) self.old self.new }
    {
        let len = u32::decode(self)?;
        self.read_raw(len as usize)
    }

    pub(crate) fn read_shared_bytes(&mut self) -> Result<SharedBytes, DecodeError>
        ensures { Reads byte_string (result_ok result) self.old self.new }
    {
        let len = u32::decode(self)?;
        self.share_raw(len as usize)
    }

    pub(crate) fn read_shared_short_bytes(&mut self) -> Result<SharedBytes, DecodeError>
        ensures { Reads short_byte_string (result_ok result) self.old self.new }
    {
        let len = compact::decode(self)?;
        self.share_raw(len as usize)
    }

    #[inline]
    fn share_raw(&mut self, len: usize) -> Result<SharedBytes, DecodeError>
        ensures { Reads (raw_bytes len) (result_ok result) self.old self.new }
    {
        if len > self.len() {
            return Err(self.error(DecodeErrorKind::UnexpectedEnd));
        }
        let shared = self.share_first(len);
        self.skip(len);
        Ok(shared)
    }

    #[inline]
    fn share_first(&self, len: usize) -> SharedBytes
        requires { len ≤ length self.now }
        ensures { result ≡ take len self.now }
    {
        let Some(file) = self.file else {
            return SharedBytes::copy_of(self.bytes.split_at(len).0);
        };
        let start = self.end - self.bytes.len();
        SharedBytes::new(file, start, start + len)
    }

    #[inline]
    fn skip(&mut self, len: usize)
        requires { len ≤ length self.old }
        ensures { self.new ≡ drop len self.old }
    {
        self.bytes = self.bytes.split_at(len).1;
    }

    pub fn read_long_bytes(&mut self) -> Result<&'a [u8], DecodeError>
        ensures { Reads long_byte_string (option_copied (result_ok result)) self.old self.new }
    {
        let len = u64::decode(self)?;
        self.read_raw(len as usize)
    }

    #[inline(always)]
    pub fn read_short_bytes(&mut self) -> Result<&'a [u8], DecodeError>
        ensures { Reads short_byte_string (option_copied (result_ok result)) self.old self.new }
    {
        let len = compact::decode(self)?;
        self.read_raw(len as usize)
    }

    #[inline(always)]
    pub fn read_str(&mut self) -> Result<&'a str, DecodeError>
        ensures { Reads text_ (option_copied (result_ok result)) self.old self.new }
    {
        let bytes = self.read_short_bytes()?;
        match std::str::from_utf8(bytes) {
            Ok(string) => Ok(string),
            Err(_) => Err(self.error(DecodeErrorKind::InvalidUtf8)),
        }
    }

    /// How many items the list that starts here has.
    pub fn read_count(&mut self) -> Result<usize, DecodeError>
        ensures { Reads (compact w32) (result_ok result) self.old self.new }
    {
        Ok(compact::decode(self)? as usize)
    }

    pub fn read_list<T: Encode>(&mut self) -> Result<Vec<T>, DecodeError>
        ensures {
            Reads (list_of T-Encode.format) ((result_ok result)) self.old self.new
        }
    {
        let len = compact::decode(self)? as usize;

        // The length may be wrong, so don't allocate for more items than there are bytes.
        let mut items = Vec::with_capacity(len.min(self.len()));
        for _index in 0..len {
            items.push(T::decode(self)?);
        }
        Ok(items)
    }
}
