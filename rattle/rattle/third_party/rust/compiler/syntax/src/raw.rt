// Modified by Anthropic, 2026-12-14

//! Raw strings.

ghost { from Rattle.syntax.specs.Literals use raw_text };
ghost {
  from Rattle.syntax.specs.Tokens use after_letters, closing_raw, hash_count, raw_string, starts_raw
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use ◌==◌ };
ghost { from std.Option use map as option_map };

use crate::scan::{byte_at, part};
use crate::token::TokenKind;

#[inline(always)]
pub fn starts_raw(text: &[u8]) -> bool
    ensures { result ≡ starts_raw text.now }
{
    // Far fewer words pass this test than start with an `r`, a `b` or a `c`.
    (may_open(byte_at(text, 1)) || may_open(byte_at(text, 2))) && has_opener(text)
}

#[inline(always)]
fn may_open(byte: u8) -> bool
    ensures { result ≡ (byte == 0x22 || byte == b'#') }
{
    byte == b'"' || byte == b'#'
}

#[cold]
fn has_opener(text: &[u8]) -> bool
    ensures { result ≡ starts_raw text.now }
{
    byte_at(text, after_letters(text) - 1) == b'r' && byte_at(text, first_quote(text)) == b'"'
}

#[cold]
pub fn raw_string(text: &[u8]) -> (TokenKind, usize)
    ensures token { raw_string text.now ≡ result }
    ensures in_bounds { (result.1 ≤ length text.now) × (0 < length text.now → 0 < result.1) }
{
    let quote = first_quote(text);
    match closing_raw(text, quote - after_letters(text), quote + 1) {
        Some(index) => (TokenKind::Quoted, index + 1),
        None => (TokenKind::Unknown, text.len()),
    }
}

/// What lies between a token's quotes.
pub(crate) fn raw_text(token: &str) -> Option<&str>
    ensures { option_map (λ it. it.now) result ≡ raw_text token.now }
{
    let bytes = token.as_bytes();
    let first = first_quote(bytes);
    let closer_len = first - after_letters(bytes) + 1;
    if first >= bytes.len() || closer_len >= bytes.len() - first {
        return None;
    }

    let last = bytes.len() - closer_len;
    if bytes[first] != b'"' || bytes[last] != b'"' {
        return None;
    }
    Some(part(token, first + 1, last))
}

#[inline(always)]
fn after_letters(text: &[u8]) -> usize
    ensures { (result ≡ after_letters text.now) × (1 ≤ result) × (result ≤ 2) }
{
    if matches!(byte_at(text, 0), b'b' | b'c') {
        2
    } else {
        1
    }
}

/// Where the opening quote has to be.
fn first_quote(text: &[u8]) -> usize
    ensures end { result ≡ after_letters text.now + hash_count text.now }
    ensures in_bounds { result ≤ length text.now + 2 }
{
    let mut end = after_letters(text);
    while end < text.len() && text[end] == b'#' {
        end += 1;
    }
    end
}

fn closing_raw(text: &[u8], hashes: usize, start: usize) -> Option<usize>
    ensures index { result ≡ closing_raw hashes 0 start (drop start text.now) }
    ensures in_bounds { IfSome result (λ index. index < length text.now) }
{
    let (mut seen, mut index) = (0usize, start);
    while index < text.len() {
        seen = if text[index] == b'"' {
            1
        } else if text[index] == b'#' && seen > 0 {
            seen + 1
        } else {
            0
        };
        if seen > hashes {
            return Some(index);
        }
        index += 1;
    }
    None
}
