// Modified by Anthropic, 2026-12-14

//! Showing text as a literal.

use crate::fmt::{Formatter, Result, escape};

pub(super) fn show(f: &mut Formatter<'_>, text: &str) -> Result
    ensures { specs.fmt.Shows (specs.debug.quoted text.now) f.old f.new result }
{
    f.write_str("\"")?;
    show_inside(f, text)?;
    f.write_str("\"")
}

/// What goes between the quotes.
pub(crate) fn show_inside(f: &mut Formatter<'_>, mut rest: &str) -> Result
    ensures {
        specs.fmt.Shows
            (λ bytes. (characters : List ℕ) × specs.utf8.Encodes characters rest.now
                × specs.debug.all_escaped characters bytes)
            f.old f.new result
    }
{
    loop {
        let (plain, others) = rest.split_at_checked(plain_len(rest.as_bytes())).unwrap_or(("", rest));
        let mut characters = others.chars();
        let Some(character) = characters.next() else { return f.write_str(plain) };
        f.write_str(plain)?;
        escape(f, character, '"')?;
        rest = characters.as_str();
    }
}

/// How many of the first bytes are ASCII that needs no escape.
fn plain_len(bytes: &[u8]) -> usize
    ensures { specs.debug.ArePlain (take result bytes.now) }
{
    let (mut len, whole) = (0, bytes.len());
    while len < whole && is_plain(bytes[len]) {
        len += 1;
    }
    len
}

#[inline]
fn is_plain(byte: u8) -> bool
    ensures { result ≡ true → specs.debug.IsPlain byte }
{
    (byte >= b' ') & (byte <= b'~') & (byte != b'"') & (byte != b'\\')
}
