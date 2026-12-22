// Modified by Anthropic, 2026-12-14

//! Taking a character from either end of a text. A text is known to be UTF-8, so this checks nothing.

use super::RefStr;
use super::utf8::is_continuation;

impl<'a> RefStr<'a> {
    #[inline]
    pub(super) fn first_char(self) -> Option<char>
        ensures takes { specs.utf8.Takes specs.utf8.IsFirst self.now result (drop (specs.utf8.width result) self.now) }
        ensures is_utf8 { specs.str.is_utf8 self.now ≡ true }
    {
        self.split_first_char().0
    }

    #[inline]
    pub(super) fn last_char(self) -> Option<char>
        ensures {
            specs.utf8.Takes specs.utf8.IsLast self.now result (take (length self.now - specs.utf8.width result) self.now)
        }
    {
        self.split_last_char().0
    }

    /// The first character, and the text after it.
    #[inline]
    pub(super) fn split_first_char(self) -> (Option<char>, &'a str)
        ensures takes { specs.utf8.Takes specs.utf8.IsFirst self.now result.0 result.1.now }
        ensures rest { result.1.now ≡ drop (specs.utf8.width result.0) self.now }
        ensures is_utf8 { specs.str.is_utf8 self.now ≡ true }
    {
        if self.bytes.len() == 0 {
            return (None, self);
        }
        let (first, rest) = self.first_and_rest();
        (Some(first), rest)
    }

    /// The same, of a text that has a character.
    #[inline]
    pub(super) fn first_and_rest(self) -> (char, &'a str)
        requires { 0 < length self.now }
        ensures first { specs.utf8.IsFirst self.now result.0 result.1.now }
        ensures rest { result.1.now ≡ drop (length (specs.utf8.encode result.0)) self.now }
    {
        let bytes = self.bytes;
        let (first, len) = decode_first(bytes);
        (first, RefStr { bytes: bytes.split_at(len).1 })
    }

    /// The same, with the character's length.
    #[inline]
    pub(super) fn first_len_and_rest(self) -> (char, usize, &'a str)
        requires { 0 < length self.now }
        ensures first { specs.utf8.IsFirst self.now result.0 result.2.now }
        ensures len { result.1 ≡ length (specs.utf8.encode result.0) }
    {
        let bytes = self.bytes;
        let (first, len) = decode_first(bytes);
        (first, len, RefStr { bytes: bytes.split_at(len).1 })
    }

    /// The last character, and the text before it.
    #[inline]
    pub(super) fn split_last_char(self) -> (Option<char>, &'a str)
        ensures takes { specs.utf8.Takes specs.utf8.IsLast self.now result.0 result.1.now }
        ensures rest { result.1.now ≡ take (length self.now - specs.utf8.width result.0) self.now }
        ensures some { result.0 ≡ None → length self.now ≡ 0 }
        ensures is_utf8 { specs.str.is_utf8 result.1.now ≡ true }
    {
        if self.bytes.len() == 0 {
            return (None, self);
        }
        let (last, rest) = self.last_and_rest();
        (Some(last), rest)
    }

    /// The same, of a text that has a character.
    #[inline]
    pub(super) fn last_and_rest(self) -> (char, &'a str)
        requires { 0 < length self.now }
        ensures last { specs.utf8.IsLast self.now result.0 result.1.now }
        ensures rest { result.1.now ≡ take (length self.now - length (specs.utf8.encode result.0)) self.now }
        ensures is_utf8 { specs.str.is_utf8 result.1.now ≡ true }
    {
        let bytes = self.bytes;
        let start = last_boundary(bytes);
        let (front, back) = bytes.split_at(start);
        let (last, _) = decode_first(back);
        prove! { specs.utf8.IsLast bytes.now last front.now };
        (last, RefStr { bytes: front })
    }
}

/// The first character, and its length.
#[inline]
fn decode_first(bytes: &[u8]) -> (char, usize)
    requires { 0 < length bytes.now × (specs.str.is_utf8 bytes.now ≡ true) }
    ensures first { specs.utf8.IsFirst bytes.now result.0 (drop result.1 bytes.now) }
    ensures len { (result.1 ≡ length (specs.utf8.encode result.0)) × result.1 ≤ length bytes.now }
    ensures rest { specs.str.is_utf8 (drop result.1 bytes.now) ≡ true }
{
    let (code, len) = assemble(bytes);
    prove! {
        specs.utf8.IsFirst bytes.now code (drop len bytes.now)
        × (len ≡ length (specs.utf8.encode code))
        × len ≤ length bytes.now
        × (specs.str.is_utf8 (drop len bytes.now) ≡ true)
    };
    (unsafe { char::from_u32_unchecked(code) }, len)
}

#[inline]
fn assemble(bytes: &[u8]) -> (u32, usize)
    requires { specs.str.following (specs.utf8.byte_at bytes.now 0) < length bytes.now }
    ensures {
        let at = specs.utf8.byte_at bytes.now in
        (c : ℕ)
        → specs.utf8.Spells (at 0) (at 1) (at 2) (at 3) c
        → (result.0 ≡ c) × (result.1 ≡ length (specs.utf8.encode c))
    }
{
    let first = byte(bytes, 0);
    if first < 0x80 {
        return (first, 1);
    }
    let six_bits = byte(bytes, 1) % 0x40;
    if first < 0xe0 {
        return (first % 0x20 * 0x40 + six_bits, 2);
    }
    let twelve_bits = six_bits * 0x40 + byte(bytes, 2) % 0x40;
    if first < 0xf0 {
        return (first % 0x10 * 0x1000 + twelve_bits, 3);
    }
    (first % 8 * 0x4_0000 + twelve_bits * 0x40 + byte(bytes, 3) % 0x40, 4)
}

#[inline]
fn byte(bytes: &[u8], index: usize) -> u32
    requires { index < length bytes.now }
    ensures { result ≡ specs.utf8.byte_at bytes.now index }
{
    bytes[index] as u32
}

/// Where the last character starts.
#[inline]
fn last_boundary(bytes: &[u8]) -> usize
    requires { 0 < length bytes.now × (specs.str.is_utf8 bytes.now ≡ true) }
    ensures fits { result < length bytes.now }
    ensures cuts {
        (specs.str.is_utf8 (take result bytes.now) ≡ true) × (specs.str.is_utf8 (drop result bytes.now) ≡ true)
    }
    ensures is_last { (later : ℕ) → result < later → specs.str.IsBoundary bytes.now later → later ≡ length bytes.now }
{
    let mut start = bytes.len() - 1;
    while is_continuation(bytes[start]) {
        start -= 1;
    }
    start
}
