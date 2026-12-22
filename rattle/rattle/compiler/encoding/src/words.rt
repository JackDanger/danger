// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A list of `u64` that stays in its file.

ghost { from Rattle.encoding.specs.Formats.Words use format as format_of_Words };
ghost { from Rattle.encoding.specs.Words use words_in, words_of };
ghost { from native.List use get_elem? as slice_get };

use crate::{DecodeError, Decoder, Encode, Encoder, SharedBytes};
use std::marker::Model;

#[derive(Drop)]
pub struct Words {
    bytes: SharedBytes,
}

impl Model for Words {
    ghost Value = { List ℕ };

    ghost Words = {
        λ bytes. words_in bytes
    };
}

impl Words {
    pub fn of(words: &[u64]) -> Self
        ensures { result ≡ words.now }
    {
        let mut bytes = Vec::with_capacity(words.len().saturating_mul(8));
        for word in words {
            bytes.extend_from_slice(&word.to_le_bytes());
        }
        Words {
            bytes: SharedBytes::from_vec(bytes),
        }
    }

    /// It is false of copies.
    pub fn is_same_as(&self, other: &Words) -> bool
        ensures { result ≡ true → self.now ≡ other.now }
    {
        self.bytes.is_shared_with(&other.bytes)
    }

    /// The same words, in the same file.
    pub fn share(&self) -> Self
        ensures { result ≡ self.now }
    {
        Words {
            bytes: self.bytes.clone(),
        }
    }

    /// For a loop that reads many, by [`word_in`].
    #[inline(always)]
    pub(crate) fn rows(&self) -> &[[u8; 8]]
        ensures { words_of result.now ≡ self.now }
    {
        self.bytes.as_slice().as_chunks::<8>().0
    }

    #[inline(always)]
    pub fn len(&self) -> usize
        ensures value { result ≡ length self.now }
        ensures small { result < 2 ^ 61 }
    {
        self.bytes.len() / 8
    }

    #[inline(always)]
    pub fn get(&self, index: usize) -> u64
        requires { index < length self.now }
        ensures { slice_get self.now index ≡ Some result }
    {
        word_in(self.rows(), index)
    }

    pub fn to_vec(&self) -> Vec<u64>
        ensures { result ≡ self.now }
    {
        let mut words = Vec::with_capacity(self.len());
        for index in 0..self.len() {
            words.push(self.get(index));
        }
        words
    }
}

#[inline(always)]
pub(crate) fn word_in(rows: &[[u8; 8]], index: usize) -> u64
    requires { index < length (words_of rows.now) }
    ensures { slice_get (words_of rows.now) index ≡ Some result }
{
    u64::from_le_bytes(rows[index])
}

impl Encode for Words {
    ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };
    ghost { from Rattle.encoding.specs.Words use words_in, words_of };

    ghost format = { format_of_Words };

    fn encode(&self, out: &mut Encoder) {
        self.bytes.encode(out);
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let bytes = SharedBytes::decode(input)?;
        Ok(Words { bytes })
    }
}
