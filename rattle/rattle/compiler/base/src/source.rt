// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Source files.

ghost { from Rattle.base.specs.SourceFile use column_of, is_newline, line_of };
ghost { from Rattle.base.specs.Span use IsPiece, shift, text_at };
ghost { from Rattle.base.specs.Text use Text };
ghost {
  from Rattle.core.specs.Lemmas.Traits.PartialCmp use of_equivalence as partial_equiv_from_equiv
};
ghost { from Rattle.limits.specs.TheConstants use MAX_FILE_BYTES };
ghost { from Rattle.std_lemmas.specs.Comparisons use bytes_eq };
ghost {
  from Rattle.std_lemmas.specs.Lemmas.Comparisons use IsEquivalence-bytes_eq as nat_list_eq_equiv
};
ghost { from RattleLemmas.Lists use count_by, suffix_length as suffix_len };
ghost { from RattleLemmas.Options use IfSome, IsSome };
ghost { from RattleLemmas.Results use IfOk, IsOk };
ghost { from RattleLemmas.Text use is_char_start };

use crate::Span;
use std::marker::Model;

/// The text of a source file. Every offset in it fits a `u32`.
///
/// Below, `origin` is the offset in the file that a [`Span`] counts from.
#[derive(Debug, Drop)]
pub struct SourceFile {
    text: String,
    ghost invariant: {
        length (text) ≤ MAX_FILE_BYTES
    },
}

/// The file has more than [`limits::MAX_FILE_BYTES`] bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FileTooLarge;

impl Model for SourceFile {
    ghost Value = { Text };

    ghost SourceFile = {
        λ text. text
    };
}

impl SourceFile {
    pub fn new(text: String) -> Result<Self, FileTooLarge>
        ensures succeeds { IsOk result ↔ (length (text) ≤ MAX_FILE_BYTES) }
        ensures text { IfOk result (λ file. file ≡ text) }
    {
        if text.len() > limits::MAX_FILE_BYTES as usize {
            return Err(FileTooLarge);
        }
        Ok(SourceFile { text })
    }

    #[inline]
    pub fn as_str(&self) -> &str
        ensures text { result.now ≡ self.now }
        ensures fits { length result.now ≤ MAX_FILE_BYTES }
    {
        self.text.as_str()
    }

    pub fn snippet_at(&self, origin: u32, span: Span) -> &str
        requires { IsPiece self.now (shift origin span) }
        ensures { result.now ≡ text_at self.now (shift origin span) }
    {
        let start = origin as usize + span.start() as usize;
        &self.text.as_str()[start..start + span.len() as usize]
    }

    /// The text of a span, unless it leaves the file or splits a character.
    pub fn find_snippet(&self, origin: u32, span: Span) -> Option<&str>
        ensures found { IsSome result ↔ IsPiece self.now (shift origin span) }
        ensures text { IfSome result λ it. it.now ≡ text_at self.now (shift origin span) }
    {
        let start = origin as usize + span.start() as usize;
        self.text.get(start..start + span.len() as usize)
    }

    /// The line on which a span starts, or the last line if it starts past the end.
    pub fn line(&self, origin: u32, span: Span) -> usize
        ensures { result ≡ line_of self.now (origin + span.start) }
    {
        let before = self.before(origin, span);
        1 + before.iter().filter(|byte| **byte == b'\n').count()
    }

    /// The column in which a span starts, or that of the file's end if it starts past it.
    pub fn column(&self, origin: u32, span: Span) -> usize
        ensures { result ≡ column_of self.now (origin + span.start) }
    {
        let before = self.before(origin, span);
        1 + count_characters(&before[before.len() - last_line_len(before)..])
    }

    fn before(&self, origin: u32, span: Span) -> &[u8]
        ensures text { result.now ≡ take (origin + span.start) self.now }
        ensures fits { length result.now ≤ MAX_FILE_BYTES }
    {
        let offset = origin as usize + span.start() as usize;
        let bytes = self.text.as_bytes();
        if offset < bytes.len() {
            &bytes[..offset]
        } else {
            bytes
        }
    }
}

fn last_line_len(text: &[u8]) -> usize
    ensures len { result ≡ suffix_len (λ byte. not (is_newline byte)) text.now }
    ensures fits { result ≤ length text.now }
{
    text.iter().rev().take_while(|byte| **byte != b'\n').count()
}

fn count_characters(text: &[u8]) -> usize
    ensures count { result ≡ count_by is_char_start text.now }
    ensures fits { result ≤ length text.now }
{
    // Every byte but UTF-8's continuation bytes starts a character.
    text.iter()
        .filter(|byte| **byte < 0x80 || **byte >= 0xc0)
        .count()
}

impl PartialEq for SourceFile {
    ghost eq = { bytes_eq };

    ghost laws = {
        record {
          symm = (partial_equiv_from_equiv nat_list_eq_equiv).symm;
          trans = (partial_equiv_from_equiv nat_list_eq_equiv).trans; }
    };

    fn eq(&self, other: &Self) -> bool {
        self.text == other.text
    }
}

impl Eq for SourceFile {
    ghost laws = {
        record {
          refl = (nat_list_eq_equiv).refl;
          symm = (nat_list_eq_equiv).symm;
          congr = (nat_list_eq_equiv).congr; }
    };
}
