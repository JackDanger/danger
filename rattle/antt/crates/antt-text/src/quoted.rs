// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Modified by Danger Contributors (2026): escape confusable operator/digit/letter lookalikes to match `lexer::is_forbidden`

//! A quoted text, `"…"`: how one is read and how one is written. One pair of
//! functions for the surface lexer, `antt fmt`, the printer and the native extensions whose literals
//! are written so.
//!
//! **Read.** Between the quotes stands any character but `"`, `\` and the newline, or an escape. The
//! escapes are Rust's for a string literal: `\\ \" \' \n \r \t \0`, `\xHH` up to `7F`, and `\u{…}` of one to
//! six hexadecimal digits that name a Unicode scalar value. Two departures from Rust: a text ends on its line
//! (no raw newline, no `\` at a line's end), and there is no raw form.
//!
//! **Written.** One spelling for one text, by a closed rule that does not move with the Rust toolchain:
//! a character stands raw, but for `\\`, `\"`, the four short escapes `\n \r \t \0`, and the characters that antt
//! allows in no text ([`escaped`]), which are written `\u{…}` in lower case with no leading zero.

use crate::lexer::{invisible, is_confusable_lookalike};

/// Why a quoted text cannot be read, and at which byte of it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fault {
    pub at: usize,
    pub why: String,
}

/// The quoted text that `src` begins with: how many bytes it takes, both quotes counted, and the text that it
/// spells.
///
/// # Panics
/// If `src` does not begin with a quote.
pub fn scan(src: &str) -> Result<(usize, String), Fault> {
    assert!(src.starts_with('"'), "a quoted text begins with a quote");
    let (mut text, mut at) = (String::new(), 1);
    while let Some(c) = src[at..].chars().next() {
        match c {
            '"' => return Ok((at + 1, text)),
            '\n' => break,
            '\\' if src.len() == at + 1 => break,
            '\\' => {
                let (c, len) = escape(&src[at + 1..]).map_err(|why| Fault {
                    at,
                    why: why.to_string(),
                })?;
                text.push(c);
                at += 1 + len;
            }
            _ => {
                text.push(c);
                at += c.len_utf8();
            }
        }
    }
    Err(Fault {
        at: 0,
        why: r"this text has no closing quote on its line; a text ends on its line: write `\n` for a newline in it".to_string(),
    })
}

/// The character that the escape spells whose backslash `after` follows, and how many bytes of `after` it takes.
fn escape(after: &str) -> Result<(char, usize), &'static str> {
    let hex = |digits: &str| {
        let all = digits.bytes().all(|b| b.is_ascii_hexdigit());
        u32::from_str_radix(digits, 16).ok().filter(|_| all)
    };
    match after.chars().next() {
        Some('x') => (after.get(1..3).and_then(hex).filter(|&n| n < 0x80))
            .and_then(char::from_u32)
            .map(|c| (c, 3))
            .ok_or(r"`\x` takes two hexadecimal digits, up to 7F; write a later character itself, or as `\u{…}`"),
        Some('u') => {
            let digits = after[1..].strip_prefix('{').and_then(|b| b.split_once('}'));
            let digits = digits.map(|(d, _)| d).filter(|d| (1..=6).contains(&d.len()));
            let n = digits.and_then(hex).ok_or(
                r"`\u` takes one to six hexadecimal digits in braces, as in `\u{3bb}`",
            )?;
            let c = char::from_u32(n)
                .ok_or("this is no Unicode scalar value: those are 0 to D7FF and E000 to 10FFFF")?;
            Ok((c, digits.map_or(0, str::len) + 3))
        }
        Some(c @ ('\\' | '"' | '\'')) => Ok((c, 1)),
        Some('n') => Ok(('\n', 1)),
        Some('r') => Ok(('\r', 1)),
        Some('t') => Ok(('\t', 1)),
        Some('0') => Ok(('\0', 1)),
        _ => Err(r#"no such escape; the escapes are `\\ \" \' \n \r \t \0 \xHH \u{…}`"#),
    }
}

/// By characters alone: how many bytes the quoted text takes that `src` begins with, both quotes counted. It runs
/// from its `"` to the next `"` on the line that no backslash takes along. `None`: `src` begins with no `"`, or the
/// line ends first. No escape is judged: a backslash takes the next character along, whatever that is, but for a
/// newline. Where [`scan`] reads a text, this is its length. It serves the surface lexer's rule of what is a
/// comment, which passes over quoted texts without reading them.
pub fn extent(src: &str) -> Option<usize> {
    // (bytes: in UTF-8 an ASCII character's byte stands for nothing else)
    let text = src.as_bytes();
    if text.first() != Some(&b'"') {
        return None;
    }
    let mut at = 1;
    loop {
        match *text.get(at)? {
            b'\n' => return None,
            b'"' => return Some(at + 1),
            b'\\' if text.get(at + 1) != Some(&b'\n') => at += 2,
            _ => at += 1,
        }
    }
}

/// The byte literal that `src` begins with, as Rust writes one, `b'a'`: how many bytes it takes, and its number. Between the quotes stands one ASCII character that can be seen, or a
/// space, but not `'` or `\`; or an escape, `\xHH` up to FF.
pub fn byte(src: &str) -> Option<(usize, u8)> {
    let (n, len) = match src.strip_prefix("b'")?.as_bytes() {
        [b'\\', b'x', hex @ ..] => {
            let digits = std::str::from_utf8(hex.get(..2)?).ok()?;
            let all = digits.bytes().all(|b| b.is_ascii_hexdigit());
            (u8::from_str_radix(digits, 16).ok().filter(|_| all)?, 4)
        }
        [b'\\', b'u', ..] | [b'\'', ..] => return None,
        [b'\\', ..] => (escape(&src[3..]).ok()?.0 as u8, 2),
        [c @ b' '..=b'~', ..] => (*c, 1),
        _ => return None,
    };
    (src.as_bytes().get(2 + len) == Some(&b'\'')).then_some((3 + len, n))
}

/// The text that `written` spells, if it is one quoted text and nothing more.
pub fn read(written: &str) -> Option<String> {
    if !written.starts_with('"') {
        return None;
    }
    scan(written)
        .ok()
        .filter(|&(len, _)| len == written.len())
        .map(|(_, text)| text)
}

/// `text` as it is written, quotes and all. [`read`] gives it back.
pub fn write(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for c in text.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            _ if escaped(c) => out.push_str(&format!("\\u{{{:x}}}", u32::from(c))),
            _ => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Whether `c` is one of the characters that antt allows in no text ([`crate::lexer::is_forbidden`]) or the
/// newline. The control characters and the white space are written out here, where that function asks
/// Rust's tables, so that how a text is written cannot move with the toolchain; a test holds the two together.
fn escaped(c: char) -> bool {
    matches!(c,
        '\0'..='\u{1f}' | '\u{7f}'..='\u{a0}' | '\u{1680}' | '\u{2000}'..='\u{200a}'
        | '\u{2028}' | '\u{2029}' | '\u{202f}' | '\u{205f}' | '\u{3000}')
        || invisible(c).is_some()
        || is_confusable_lookalike(c)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_is_escaped_is_what_no_text_may_hold() {
        for c in (0..=0x10FFFF).filter_map(char::from_u32) {
            let forbidden = crate::lexer::is_forbidden(c) || c == '\n';
            assert_eq!(escaped(c), forbidden, "U+{:04X}", u32::from(c));
        }
    }

    #[test]
    fn a_written_text_is_read_back_and_holds_nothing_that_no_text_may_hold() {
        let every = (0..=0x10FFFF).filter_map(char::from_u32);
        let mut texts: Vec<String> = every.map(String::from).collect();
        for t in [
            "",
            "a b",
            "--",
            "a--b",
            "{-",
            "{--}",
            "---",
            "-{-",
            "\\n",
            "\"\"",
            "λ → ∷",
            "a\u{301}",
        ] {
            texts.push(t.to_string());
        }
        for t in &texts {
            let w = write(t);
            assert_eq!(read(&w).as_ref(), Some(t), "{w}");
            assert!(
                !w.chars().any(crate::lexer::is_forbidden) && !w.contains('\n'),
                "{w}"
            );
            assert_eq!(extent(&w), Some(w.len()), "{w}");
        }
    }

    /// What [`extent`] takes for a text, by characters alone, and what it does not.
    #[test]
    fn how_far_a_text_goes_by_characters_alone() {
        for (src, len) in [
            (r#""""#, Some(2)),
            (r#""a -- b" c"#, Some(8)),
            (r#""a\"b" c"#, Some(6)),
            (r#""a\\" c""#, Some(5)),
            (r#""\q" c"#, Some(4)),
            (r#""λ" c"#, Some(4)),
            ("\"abc", None),
            ("\"abc\ndef\"", None),
            ("\"abc\\\ndef\"", None),
            ("\"abc\\", None),
            ("\"", None),
            ("a\"b\"", None),
            ("", None),
        ] {
            assert_eq!(extent(src), len, "{src:?}");
        }
    }

    #[test]
    fn one_spelling() {
        for (written, canonical) in [
            (r#""\x41\u{42}\u{0043}""#, r#""ABC""#),
            (r#""\'""#, r#""'""#),
            (r#""\u{a}\x09\u{0}""#, r#""\n\t\0""#),
            (r#""\u{200B}\u{7f}""#, r#""\u{200b}\u{7f}""#),
            (r#""a -\u{2d} b""#, r#""a -- b""#),
            (r#""{\u{2d}""#, r#""{-""#),
        ] {
            assert_eq!(write(&read(written).expect(written)), canonical);
        }
    }

    #[test]
    fn what_is_refused() {
        for (written, at, words) in [
            ("\"abc", 0, "no closing quote"),
            ("\"abc\ndef\"", 0, "no closing quote"),
            ("\"abc\\", 0, "no closing quote"),
            ("\"abc\\\ndef\"", 4, "no such escape"),
            (r#""a\q""#, 2, "no such escape"),
            (r#""\x80""#, 1, "up to 7F"),
            (r#""\x4""#, 1, "two hexadecimal digits"),
            (r#""\u{}""#, 1, "one to six"),
            (r#""\u{1234567}""#, 1, "one to six"),
            (r#""\u{1_0}""#, 1, "one to six"),
            (r#""\u41""#, 1, "in braces"),
            (r#""\u{d800}""#, 1, "no Unicode scalar value"),
            (r#""\u{dfff}""#, 1, "no Unicode scalar value"),
            (r#""\u{110000}""#, 1, "no Unicode scalar value"),
        ] {
            let fault = scan(written).expect_err(written);
            assert_eq!(fault.at, at, "{written}");
            assert!(fault.why.contains(words), "{written}: {}", fault.why);
        }
        // what follows the closing quote is not the text's
        assert_eq!(scan(r#""ab" c"#), Ok((4, "ab".to_string())));
        assert_eq!(read(r#""ab" c"#), None);
        assert_eq!(read("ab"), None);
    }
}
