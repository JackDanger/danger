// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Parts of a file that stay in it, for values of which few are ever read.

ghost { from Rattle.base.specs.Text use Bytes, Text };
ghost { from Rattle.core.specs.Text.Utf8 use IsUtf8 };
ghost { from Rattle.encoding.specs.Formats.SharedSharedBytes use format as format_of_SharedBytes };
ghost { from Rattle.encoding.specs.Formats.SharedSharedText use format as format_of_SharedText };
ghost { from RattleLemmas.Lists use slice as slice_range };

use crate::{DecodeError, DecodeErrorKind, Decoder, Encode, Encoder};
use std::marker::Model;
use std::str;
use std::sync::Arc;

#[derive(Drop)]
pub struct SharedBytes {
    file: Arc<Vec<u8>>,
    start: usize,
    end: usize,
    ghost invariant: {
        (start ≤ end) × (end ≤ length file)
    },
}

impl Model for SharedBytes {
    ghost Value = { Bytes };

    ghost SharedBytes = {
        λ file start end. slice_range file start end
    };
}

impl SharedBytes {
    #[inline]
    pub(crate) fn new(file: &Arc<Vec<u8>>, start: usize, end: usize) -> Self
        requires { (start ≤ end) × (end ≤ length file.now) }
        ensures { result ≡ slice_range file.now start end }
    {
        SharedBytes {
            file: file.clone(),
            start,
            end,
        }
    }

    pub(crate) fn copy_of(bytes: &[u8]) -> Self
        ensures { result ≡ bytes.now }
    {
        SharedBytes::from_vec(bytes.to_vec())
    }

    pub fn from_vec(bytes: Vec<u8>) -> Self
        ensures { result ≡ bytes }
    {
        SharedBytes {
            start: 0,
            end: bytes.len(),
            file: Arc::new(bytes),
        }
    }

    /// Whether both are one part of one file.
    pub fn is_shared_with(&self, other: &SharedBytes) -> bool
        ensures { result ≡ true → self.now ≡ other.now }
    {
        Arc::ptr_eq(&self.file, &other.file) && self.start == other.start && self.end == other.end
    }

    #[inline(always)]
    pub fn len(&self) -> usize
        ensures { result ≡ length self.now }
    {
        self.end - self.start
    }

    #[inline(always)]
    pub fn as_slice(&self) -> &[u8]
        ensures { result.now ≡ self.now }
    {
        &self.file.as_slice()[self.start..self.end]
    }
}

impl Clone for SharedBytes {
    ghost { from Rattle.core.specs.Traits.Clone use always };

    ghost is_clone = { λ it clone. clone ≡ it };
    ghost exact = { always };

    fn clone(&self) -> Self {
        SharedBytes::new(&self.file, self.start, self.end)
    }
}

impl Encode for SharedBytes {
    ghost format = { format_of_SharedBytes };

    fn encode(&self, out: &mut Encoder) {
        out.write_bytes(self.as_slice());
    }

    #[inline]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        input.read_shared_bytes()
    }
}

#[derive(Drop)]
pub struct SharedText {
    bytes: SharedBytes,
    ghost invariant: {
        IsUtf8 bytes
    },
}

impl Model for SharedText {
    ghost Value = { Text };

    ghost SharedText = {
        λ bytes. bytes
    };
}

impl SharedText {
    pub fn as_str(&self) -> &str
        ensures { result.now ≡ self.now }
    {
        let Ok(text) = str::from_utf8(self.bytes.as_slice()) else {
            unreachable!();
        };
        text
    }
}

impl Encode for SharedText {
    ghost format = { format_of_SharedText };

    fn encode(&self, out: &mut Encoder) {
        out.write_str(self.as_str());
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let bytes = input.read_shared_short_bytes()?;
        match str::from_utf8(bytes.as_slice()) {
            Ok(_) => Ok(SharedText { bytes }),
            Err(_) => Err(input.error(DecodeErrorKind::InvalidUtf8)),
        }
    }
}
