// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds where a piece of antt text ends, by antt's own rules for comments and strings.

ghost {
  from Rattle.syntax.specs.AnttText use
    antt_len, antt_step, closes_literal, ends_word, holds_its_columns, is_code, is_escape,
    is_plain_byte, line_len, literal_len, matched_len, step_in_comment, step_in_gap, step_in_word
};
ghost { from Rattle.syntax.specs.Internal.Cursor use open_comments };
ghost { from RattleLemmas.Results use result_ok };
ghost { from native.Bool use leb as nat_le };

use crate::error::Error;
use crate::scan::{byte_at, comment_end};

#[derive(Clone, Copy)]
enum Mode {
    /// Where a word may start.
    Gap,
    Word,
    LineComment,
    /// Inside `{- -}`, and this many more of them.
    BlockComment(usize),
    InString,
    /// Inside `« »`.
    EscapedName,
}

/// The length of the `{ .. }` that the text starts with.
pub fn len(text: &[u8]) -> Result<usize, Error>
    ensures { result_ok result ≡ antt_len text.now }
{
    let Some(len) = close_brace(text) else {
        return Err(Error::UnclosedBrace);
    };
    if holds_its_columns(text, len) {
        Ok(len)
    } else {
        Err(Error::ExpectedLineBreak)
    }
}

fn holds_its_columns(text: &[u8], len: usize) -> bool
    requires { len ≤ length text.now }
    ensures { result ≡ holds_its_columns text.now len }
{
    byte_at(text, 1) == b'\n' || byte_at(text, 1) == b'\r' || fits_on_line(text, len)
}

fn fits_on_line(text: &[u8], len: usize) -> bool
    requires { len ≤ length text.now }
    ensures { result ≡ nat_le len (line_len text.now) }
{
    len <= line_len(&text[..len])
}

fn line_len(text: &[u8]) -> usize
    ensures { result ≡ line_len text.now }
{
    comment_end(text, 0)
}

fn close_brace(text: &[u8]) -> Option<usize>
    ensures { result ≡ matched_len text.now }
{
    let mut mode = Mode::Gap;
    let mut depth: usize = 1;
    let mut index = 1;
    while index < text.len() {
        let byte = if is_code(mode) { text[index] } else { 0 };
        if byte == b'{' && byte_at(text, index + 1) != b'-' {
            depth += 1;
        } else if byte == b'}' {
            if depth == 1 {
                return Some(index + 1);
            }
            depth -= 1;
        }

        let (next, ignored) = step(
            mode,
            text[index],
            byte_at(text, index + 1),
            byte_at(text, index + 2),
            literal_len(text, index),
        );
        mode = next;
        index += 1 + ignored as usize;
    }
    None
}

/// Whether the text has this name outside comments and strings, and not as part of a longer dotted one.
pub fn antt_mentions(text: &[u8], name: &[u8]) -> bool {
    has_name(text, name, false)
}

/// The same, but fields may follow it, so `x.now` reads `x`.
pub fn antt_reads(text: &[u8], name: &[u8]) -> bool {
    has_name(text, name, true)
}

fn has_name(text: &[u8], name: &[u8], may_have_fields: bool) -> bool {
    let mut mode = Mode::Gap;
    let mut index = 0;
    while index < text.len() {
        if matches!(mode, Mode::Gap)
            && text.split_at(index).1.starts_with(name)
            && is_whole_name(
                text,
                index,
                index.saturating_add(name.len()),
                may_have_fields,
            )
        {
            return true;
        }

        let (next, ignored) = step(
            mode,
            text[index],
            byte_at(text, index + 1),
            byte_at(text, index + 2),
            literal_len(text, index),
        );
        mode = next;
        index += 1 + ignored as usize;
    }
    false
}

fn is_whole_name(text: &[u8], start: usize, end: usize, may_have_fields: bool) -> bool {
    let next = byte_at(text, end);

    // The dot of `λ x. ` is no part of a name.
    let may_have_dot = may_have_fields || ends_name(byte_at(text, end.saturating_add(1)));
    (start == 0 || byte_at(text, start - 1) != b'.')
        && (ends_name(next) || next == b'.' && may_have_dot)
}

fn ends_name(byte: u8) -> bool {
    matches!(
        byte,
        0 | b' ' | b'\n' | b'\r' | b'(' | b')' | b'{' | b'}' | b';' | b','
    )
}

/// The text with spaces in place of its comments. Its lines stay as they are.
pub fn antt_without_comments(text: &[u8]) -> Vec<u8> {
    let mut kept = text.to_vec();
    let mut mode = Mode::Gap;
    let mut index = 0;
    while index < text.len() {
        let (next, ignored) = step(
            mode,
            text[index],
            byte_at(text, index + 1),
            byte_at(text, index + 2),
            literal_len(text, index),
        );
        if is_in_comment(mode) || is_in_comment(next) {
            blank(&mut kept, index);
            blank(&mut kept, index + ignored as usize);
        }
        mode = next;
        index += 1 + ignored as usize;
    }
    kept
}

fn is_in_comment(mode: Mode) -> bool {
    matches!(mode, Mode::LineComment | Mode::BlockComment(_))
}

fn blank(text: &mut [u8], index: usize) {
    if index < text.len() && text[index] != b'\n' {
        text[index] = b' ';
    }
}

fn is_code(mode: Mode) -> bool
    ensures { result ≡ is_code mode }
{
    matches!(mode, Mode::Gap | Mode::Word)
}

/// The mode after a byte, and how many more bytes go with that one.
#[inline(always)]
fn step(mode: Mode, first: u8, second: u8, third: u8, literal: u8) -> (Mode, u8)
    requires { open_comments mode < 2 ^ 63 }
    ensures { result ≡ antt_step mode first second third literal }
{
    match mode {
        Mode::Gap => step_in_gap(first, second, third, literal),
        Mode::Word => step_in_word(first, second, third),
        Mode::BlockComment(outer) => step_in_comment(outer, first, second),
        _ if first == b'\n' => (Mode::Gap, 0),
        Mode::InString if first == b'"' => (Mode::Gap, 0),
        Mode::InString if first == b'\\' && second != b'\n' => (mode, 1),
        Mode::EscapedName if first == 0xc2 && second == 0xbb => (Mode::Gap, 1),
        _ => (mode, 0),
    }
}

fn step_in_gap(first: u8, second: u8, third: u8, literal: u8) -> (Mode, u8)
    ensures { result ≡ step_in_gap first second third literal }
{
    if first == b'-' && second == b'-' {
        (Mode::LineComment, 0)
    } else if literal != 0 {
        (Mode::Word, literal)
    } else {
        step_in_word(first, second, third)
    }
}

#[inline(always)]
fn literal_len(text: &[u8], start: usize) -> u8
    requires { start < length text.now }
    ensures { result ≡ literal_len text.now start }
{
    if byte_at(text, start) != b'b' || byte_at(text, start + 1) != b'\'' {
        0
    } else if is_plain_byte(byte_at(text, start + 2)) && closes_literal(text, start + 3) {
        2
    } else if is_escape(byte_at(text, start + 2), byte_at(text, start + 3))
        && closes_literal(text, start + 4)
    {
        3
    } else {
        0
    }
}

fn is_plain_byte(byte: u8) -> bool
    ensures { result ≡ is_plain_byte byte }
{
    b' ' <= byte && byte <= b'~' && byte != b'\'' && byte != b'\\'
}

fn is_escape(first: u8, second: u8) -> bool
    ensures { result ≡ is_escape first second }
{
    first == b'\\' && matches!(second, b'\\' | b'"' | b'\'' | b'n' | b'r' | b't' | b'0')
}

fn closes_literal(text: &[u8], at: usize) -> bool
    requires { at < 2 ^ 63 + 4 }
    ensures { result ≡ closes_literal text.now at }
{
    byte_at(text, at) == b'\''
        && ends_word(
            byte_at(text, at + 1),
            byte_at(text, at + 2),
            byte_at(text, at + 3),
        )
}

fn ends_word(first: u8, second: u8, third: u8) -> bool
    ensures { result ≡ ends_word first second third }
{
    match first {
        b' ' | b'\n' | b'(' | b')' | b'{' | b'}' | b'.' | b';' | b',' | b'@' | b'"' => true,
        0xc2 => second == 0xab || second == 0xbb,
        0xe2 => second == 0xa6 && (third == 0x83 || third == 0x84),
        _ => false,
    }
}

fn step_in_word(first: u8, second: u8, third: u8) -> (Mode, u8)
    ensures { result ≡ step_in_word first second third }
{
    match (first, second) {
        (b'{', b'-') => (Mode::BlockComment(0), 1),
        (b'"', _) => (Mode::InString, 0),
        (0xc2, 0xab) => (Mode::EscapedName, 1),
        (0xe2, 0xa6) if third == 0x83 || third == 0x84 => (Mode::Gap, 2),
        (b'.', b'b') if third == b'\'' => (Mode::Word, 0),
        (b' ' | b'\n' | b'(' | b')' | b'{' | b'}' | b'.' | b';' | b',' | b'@', _) => (Mode::Gap, 0),
        _ => (Mode::Word, 0),
    }
}

fn step_in_comment(outer: usize, first: u8, second: u8) -> (Mode, u8)
    requires { outer < 2 ^ 63 }
    ensures { result ≡ step_in_comment outer first second }
{
    match (first, second) {
        (b'{', b'-') => (Mode::BlockComment(outer + 1), 1),
        (b'-', b'}') if outer == 0 => (Mode::Gap, 1),
        (b'-', b'}') => (Mode::BlockComment(outer - 1), 1),
        _ => (Mode::BlockComment(outer), 0),
    }
}
