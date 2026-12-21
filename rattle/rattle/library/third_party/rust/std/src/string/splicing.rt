// Modified by Anthropic, 2026-12-14

//! Changing the middle of a string's bytes, in place.

use crate::vec::Vec;
use core::slice::copy_run;
use core::str;

pub(super) fn splice(bytes: &mut Vec<u8>, start: usize, end: usize, text: &[u8])
    requires { start ≤ end × end ≤ length bytes.old }
    ensures { bytes.new ≡ (take start bytes.old ++ text.now) ++ drop end bytes.old }
{
    let tail = bytes.len() - end;

    // This only makes room, for the part of the text that doesn't fit in the range.
    Vec::extend_from_bytes(bytes, beyond(text, end - start));

    let len = splice_within(bytes.as_mut_slice(), start, end, tail, text);
    bytes.truncate(len);
}

#[inline]
fn beyond(text: &[u8], len: usize) -> &[u8]
    ensures { length result.now ≡ length text.now - len }
{
    text.split_at(if len < text.len() { len } else { text.len() }).1
}

/// Returns the new length.
#[inline]
fn splice_within(all: &mut [u8], start: usize, end: usize, tail: usize, text: &[u8]) -> usize
    requires { start ≤ end × end + tail ≤ length all.old × start + length text.now + tail ≤ length all.old }
    ensures { take result all.new ≡ (take start all.old ++ text.now) ++ take tail (drop end all.old) }
{
    // This shows that the sums fit.
    all.len();

    let after = start + text.len();
    copy_run(all, end, after, tail);
    overwrite(all, start, text);
    after + tail
}

#[inline]
fn overwrite(all: &mut [u8], start: usize, text: &[u8])
    requires { start + length text.now ≤ length all.old }
    ensures { all.new ≡ take start all.old ++ (text.now ++ drop (length text.now) (drop start all.old)) }
{
    let (_, rest) = all.split_at_mut(start);
    rest.split_at_mut(text.len()).0.copy_from_slice(text);
}

/// Moves the characters that are kept to the front, and returns how many bytes they take.
pub(super) fn sift<F: FnMut(char) -> bool + Unconditional + Drop>(bytes: &mut [u8], mut keep: F) -> usize
    requires { specs.str.is_utf8 bytes.old ≡ true }
    ensures is_utf8 { specs.str.is_utf8 (take result bytes.new) ≡ true }
    ensures kept {
        (all kept : List ℕ)
        × specs.utf8.Encodes all bytes.old
        × specs.vec.Retains (λ state it. F-FnMut.post state it.now) keep all kept
        × (take result bytes.new ≡ specs.utf8.encode_all kept)
    }
{
    let (mut kept, mut read) = (0, 0);
    while read < bytes.len() {
        let (character, len) = char_at(bytes, read);
        if keep(character) {
            move_back(bytes, read, kept, len);
            kept += len;
        }
        read += len;
    }
    kept
}

#[inline]
fn char_at(bytes: &[u8], start: usize) -> (char, usize)
    requires { start < length bytes.now × (specs.str.is_utf8 (drop start bytes.now) ≡ true) }
    ensures first { specs.utf8.IsFirst (drop start bytes.now) result.0 (drop (start + result.1) bytes.now) }
    ensures len { 0 < result.1 × (take result.1 (drop start bytes.now) ≡ specs.utf8.encode result.0) }
    ensures parts {
        start + result.1 ≤ length bytes.now
        × (specs.str.is_utf8 (take result.1 (drop start bytes.now)) ≡ true)
        × (specs.str.is_utf8 (drop (start + result.1) bytes.now) ≡ true)
    }
{
    let mut chars = unsafe { str::from_utf8_unchecked(bytes.split_at(start).1) }.chars();
    let Some(first) = chars.next() else { core::panicking::abort("index out of bounds, or not on a char boundary") };
    prove! { specs.utf8.IsFirst (drop start bytes.now) first chars };
    (first, first.len_utf8())
}

#[inline]
fn move_back(bytes: &mut [u8], read: usize, kept: usize, len: usize)
    requires fits { kept ≤ read × read + len ≤ length bytes.old }
    requires front { specs.str.is_utf8 (take kept bytes.old) ≡ true }
    requires moved { specs.str.is_utf8 (take len (drop read bytes.old)) ≡ true }
    ensures {
        (specs.str.is_utf8 (take (kept + len) bytes.new) ≡ true)
        × (drop (read + len) bytes.new ≡ drop (read + len) bytes.old)
        × (take (kept + len) bytes.new ≡ take kept bytes.old ++ take len (drop read bytes.old))
    }
{
    if len == 1 {
        bytes[kept] = bytes[read];
        return;
    }
    copy_run(bytes, read, kept, len);
}

/// The character at a boundary, and where it ends.
#[inline]
pub(super) fn char_range(text: &str, start: usize) -> (char, usize)
    ensures range { specs.str.IsRange text.now start result.1 }
    ensures first { specs.utf8.IsFirst (drop start text.now) result.0 (drop result.1 text.now) }
    panics_only_if { ¬ (specs.str.IsBoundary text.now start) ⊎ (start ≡ length text.now) }
{
    let mut chars = text.split_at(start).1.chars();
    let Some(first) = chars.next() else { core::panicking::abort("index out of bounds, or not on a char boundary") };
    let end = text.as_bytes().len() - chars.as_str().len();
    prove! { specs.str.IsRange text.now start end × (drop end text.now ≡ chars) };
    (first, end)
}
