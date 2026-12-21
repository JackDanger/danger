// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compares two texts' tokens and comments.

ghost { from Rattle.format.specs.Formatting use is_layout, token_len, tokens };
ghost { from RattleLemmas.Tests use if◌then◌else◌, ◌==◌ };

pub(crate) fn are_same(before: &[u8], after: &[u8]) -> bool
    ensures { result ≡ true → tokens before.now ≡ tokens after.now }
{
    let (mut left, mut right) = (before, after);
    loop {
        let one = split_token(left);
        let other = split_token(right);
        if one.0 != other.0 {
            return false;
        }
        if one.0.is_empty() {
            return true;
        }
        (left, right) = (one.1, other.1);
    }
}

/// The first token, which is empty if there is none, and the text after it.
fn split_token(text: &[u8]) -> (&[u8], &[u8])
    ensures {
        tokens text.now
        ≡ (if length result.0.now == 0 then [] else result.0.now ∷ tokens result.1.now)
    }
{
    let mut rest = text;
    while !rest.is_empty() {
        if !is_layout(rest[0]) {
            return rest.split_at(token_len(rest));
        }
        rest = rest.split_at(1).1;
    }
    (rest, rest)
}

fn is_layout(byte: u8) -> bool
    ensures { result ≡ is_layout byte }
{
    byte.is_ascii_whitespace() || byte == b','
}

fn token_len(text: &[u8]) -> usize
    requires { 0 < length text.now }
    ensures len { result ≡ token_len text.now }
    ensures in_bounds { (0 < result) × (result ≤ length text.now) }
{
    if syntax::starts_raw(text) {
        syntax::raw_string(text).1
    } else if syntax::is_word(text[0]) {
        syntax::word_end(text, 0)
    } else {
        syntax::unit_len(text)
    }
}
