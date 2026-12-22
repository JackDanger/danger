// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Why decoding failed. The contracts say when it fails, but not with which error.

use std::error::Error;
use std::fmt;

#[derive(Clone, Copy, Debug)]
pub struct DecodeError {
    kind: DecodeErrorKind,
    offset: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeErrorKind {
    BadChecksum,
    UnexpectedEnd,
    /// An unknown tag, or a value that its type doesn't allow.
    InvalidValue,
    InvalidUtf8,
    TrailingBytes,
}

impl DecodeError {
    pub fn new(kind: DecodeErrorKind, offset: usize) -> Self {
        DecodeError { kind, offset }
    }

    pub fn kind(&self) -> DecodeErrorKind {
        self.kind
    }

    /// How many bytes of the file had been read when the error was found.
    pub fn offset(&self) -> usize {
        self.offset
    }
}

impl fmt::Display for DecodeError {
    ghost shows = { λ _. Some λ _. ⊤ };

    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let problem = match self.kind {
            DecodeErrorKind::BadChecksum => "bad checksum",
            DecodeErrorKind::UnexpectedEnd => "unexpected end",
            DecodeErrorKind::InvalidValue => "invalid value",
            DecodeErrorKind::InvalidUtf8 => "invalid UTF-8",
            DecodeErrorKind::TrailingBytes => "trailing bytes",
        };
        write!(f, "{problem} at offset {}", self.offset)
    }
}

impl Error for DecodeError {}
