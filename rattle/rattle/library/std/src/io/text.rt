// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Giving a `String` the bytes that were read for it.

use crate::io::read::append_text;
use crate::io::{Error, Result, message};
use crate::string::String;
use crate::vec::Vec;

/// Like `append_text`, but a text with nothing in it and too little room takes the bytes as they are.
pub(super) fn append_owned_text(
    text: &mut String,
    bytes: Vec<u8>,
    answer: Result<usize>,
) -> Result<usize>
    ensures { specs.streams.AppendsText text.old text.new bytes answer result }
{
    if !text.is_empty() || bytes.len() <= text.capacity() {
        return append_text(text, bytes.as_slice(), answer);
    }
    match String::from_utf8(bytes) {
        Ok(whole) => {
            *text = whole;
            answer
        }
        Err(_) => {
            answer?;
            Err(not_text())
        }
    }
}

pub(super) fn not_text() -> Error
    ensures { result ≡ 0 }
{
    Error::with_message(message!(InvalidData, "stream did not contain valid UTF-8"))
}
