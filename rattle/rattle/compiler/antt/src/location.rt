// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where errors are reported.

use base::Span;

/// A span of one of the caller's files, which the caller numbers as it likes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Location {
    file: u32,
    span: Span,
}

impl Location {
    /// The span counts from the start of the file.
    pub fn new(file: u32, span: Span) -> Self
        ensures { result.file ≡ file }
    {
        Location { file, span }
    }

    pub fn file(&self) -> u32
        ensures { result ≡ self.now.file }
    {
        self.file
    }

    pub fn span(&self) -> Span {
        self.span
    }

    pub fn has_start_of(&self, other: &Location) -> bool {
        let offset = other.span.start().checked_sub(self.span.start());
        self.file == other.file && matches!(offset, Some(it) if it < self.span.len())
    }

    /// The bytes `start..end` of this location.
    pub(crate) fn slice(&self, start: u32, end: u32) -> Self {
        let len = end.saturating_sub(start);
        let start = self.span().start().saturating_add(start);
        Location::new(self.file, Span::new(start, len))
    }
}
