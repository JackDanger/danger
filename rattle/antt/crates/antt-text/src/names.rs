// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a name is spelled in core text and in listings (docs/listing.md, "Names").
//!
//! The kernel takes any string for a name. A text holds only what a reader sees, so a character that
//! cannot stand for itself between double quotes is written `\u{H}`, its code in hexadecimal.

use crate::lexer::{is_forbidden, is_ident_char, keyword};
use crate::print::Printer;
pub use antt_bytes::made::*;
use std::borrow::Cow;

const _: () = assert!(crate::atoms::HOLE == crate::print::HOLE);

/// Whether `name` reads back as written, wherever a name can stand and whatever stands before and after
/// it: one plain identifier, by the lexer's own tables. (A field's name: [`text_label`].)
pub fn is_text_name(name: &str) -> bool {
    !name.is_empty()
        && name.chars().all(is_ident_char)
        && keyword(name).is_none()
        // `--` starts a comment, and so does `{-a`; `b-}` ends one
        && !name.starts_with('-')
        && !name.ends_with('-')
        // a number reads as a level or a dimension
        && !name.bytes().all(|b| b.is_ascii_digit())
}

/// `name` as the printers of core text and of listings write it: itself if it is a plain identifier,
/// else its quoted spelling, `"Core.Path.refl"`, `"◌×'◌"`, `"a\u{22}b"`, `""`.
pub fn text_name(name: &str) -> Cow<'_, str> {
    match is_text_name(name) {
        true => Cow::Borrowed(name),
        false => Cow::Owned(format!("\"{}\"", pieces(name))),
    }
}

/// A field's name in `{f : A}`, `record {f = t}` and `t.f`: like [`text_name`], except that a number stands
/// bare there (a positional field's name) if it is spelled as one writes a number. A reader may keep a
/// number by its value, in 32 bits: `01` would come back as `1`, and one of ten digits perhaps not at all.
pub fn text_label(name: &str) -> Cow<'_, str> {
    let digits = !name.is_empty() && name.len() <= 9 && name.bytes().all(|b| b.is_ascii_digit());
    match digits && (name == "0" || !name.starts_with('0')) {
        true => Cow::Borrowed(name),
        false => text_name(name),
    }
}

/// `printer`, writing names as core text spells them and marking native literals ([`Printer::marking_literals`]): for text meant to be loaded
/// again, which is what this crate prints of a session, `antt nf` and `antt type` on a core file included.
pub fn quoting(printer: Printer<'_>) -> Printer<'_> {
    (printer.writing_names(text_name).writing_labels(text_label)).marking_literals()
}

/// Whether `c` cannot stand for itself in a quoted name: the double quote, the backslash, the line end,
/// and every character that no text may hold.
pub fn is_escaped(c: char) -> bool {
    c == '"' || c == '\\' || c == '\n' || is_forbidden(c)
}

/// `text` with `\u{H}` for each of its characters that `escaped` picks.
fn escaping(text: &str, escaped: fn(char) -> bool) -> Cow<'_, str> {
    if !text.contains(escaped) {
        return Cow::Borrowed(text);
    }
    let piece = |c: char| match escaped(c) {
        true => format!("\\u{{{:x}}}", u32::from(c)),
        false => c.to_string(),
    };
    Cow::Owned(text.chars().map(piece).collect())
}

/// A name's pieces: what stands between the quotes of its quoted spelling. Two names never have the same.
pub fn pieces(name: &str) -> Cow<'_, str> {
    escaping(name, is_escaped)
}

/// A name as a comment line or a line of a report states it: its pieces, without the quotes, so that it
/// cannot end the line. The empty name alone keeps them. (No pieces hold a raw double quote.)
pub fn stated(name: &str) -> Cow<'_, str> {
    match name.is_empty() {
        true => Cow::Borrowed("\"\""),
        false => pieces(name),
    }
}

/// A message that may state names as they are, made fit for one line of a report: an escape for each
/// character that no line may hold. The double quote and the backslash stay, since the prose around a name
/// may hold them and neither ends a line.
pub fn one_line(message: &str) -> Cow<'_, str> {
    escaping(message, |c| c == '\n' || is_forbidden(c))
}

/// The name whose pieces are `pieces`. `Err`: where the first thing stands that is no piece (a byte
/// offset), and what is wrong with it. A name has one spelling, so an escape that is not needed, or not
/// written in the one way, is an error too.
pub fn of_pieces(pieces: &str) -> Result<Cow<'_, str>, (usize, String)> {
    if !pieces.contains(is_escaped) {
        return Ok(Cow::Borrowed(pieces));
    }
    let mut name = String::with_capacity(pieces.len());
    let mut rest = pieces;
    while let Some(at) = rest.find(is_escaped) {
        name.push_str(&rest[..at]);
        let here = pieces.len() - rest.len() + at;
        if !rest[at..].starts_with('\\') {
            let c = rest[at..].chars().next().expect("found there");
            let code = u32::from(c);
            return Err((
                here,
                format!("in a quoted name this character is written `\\u{{{code:x}}}`"),
            ));
        }
        let wrong = |why: &str| {
            let how = "an escape is `\\u{H}`, H the character's code in lower-case hexadecimal digits, one to six, with no leading zero";
            (here, format!("{why}: in a quoted name {how}"))
        };
        let digits = (rest[at..].strip_prefix("\\u{"))
            .and_then(|r| r.split_once('}'))
            .map(|(digits, _)| digits)
            .ok_or_else(|| wrong("this backslash begins no escape"))?;
        let plain = |b: u8| b.is_ascii_digit() || (b'a'..=b'f').contains(&b);
        if digits.is_empty() || digits.len() > 6 || !digits.bytes().all(plain) {
            return Err(wrong("this backslash begins no escape"));
        }
        if digits.len() > 1 && digits.starts_with('0') {
            return Err(wrong("this escape has a leading zero"));
        }
        let c = (u32::from_str_radix(digits, 16).ok())
            .and_then(char::from_u32)
            .ok_or_else(|| wrong("this escape is the code of no character"))?;
        if !is_escaped(c) {
            return Err((
                here,
                format!(
                    "`{c}` stands for itself in a quoted name: only a character that cannot is escaped, so that a name has one spelling"
                ),
            ));
        }
        name.push(c);
        rest = &rest[at + "\\u{}".len() + digits.len()..];
    }
    name.push_str(rest);
    Ok(Cow::Owned(name))
}
