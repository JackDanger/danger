// Modified by Anthropic, 2026-12-14

//! Comparing many bytes in one operation.

use super::RefSlice;
use super::words::read_word;
use crate::cmp::Ordering;
use crate::intrinsics;

/// Its sign orders the two as far as the shorter one goes.
#[inline]
pub(crate) fn compare_starts(left: &[u8], right: &[u8], len: usize) -> i8
    requires { len ≡ min (length left.now) (length right.now) }
    ensures {
        ((i : ℕ) → specs.hash.get_or left.now i 0 < 256)
          → ((i : ℕ) → specs.hash.get_or right.now i 0 < 256)
          → specs.cmp.text_cmp left.now right.now
            ≡ specs.cmp.and_then (specs.cmp.int_cmp result (pos 0))
              (specs.cmp.nat_cmp (length left.now) (length right.now))
    }
{
    let RefSlice { start: ours, len: _ } = left;
    let RefSlice { start: theirs, len: _ } = right;
    unsafe {
        let ours: *const u8 = intrinsics::retype(ours);
        let theirs: *const u8 = intrinsics::retype(theirs);
        intrinsics::compare_bytes(ours, theirs, len)
    }
}

#[inline]
pub(crate) fn are_equal(left: &[u8], right: &[u8]) -> bool
    ensures { result ≡ specs.cmp.text_eq left.now right.now }
{
    let len = left.len();
    if len != right.len() {
        return false;
    }
    compare_starts(left, right, len) == 0
}

#[inline]
pub(crate) fn order(left: &[u8], right: &[u8]) -> Ordering
    ensures { result ≡ specs.cmp.text_cmp left.now right.now }
{
    let (ours, theirs) = (left.len(), right.len());
    let sign = compare_starts(left, right, if ours < theirs { ours } else { theirs });

    // Which is less is hard to predict, so nothing branches on it.
    let by_length = (ours > theirs) as i8 - (ours < theirs) as i8;
    (if sign != 0 { sign } else { by_length }).cmp(&0)
}

/// From 8 to 16 bytes, nothing branches on the answer.
#[inline(always)]
pub(crate) fn are_same(left: &[u8], right: &[u8]) -> bool
    requires { length left.now ≡ length right.now }
    ensures { result ≡ true ↔ left.now ≡ right.now }
{
    let len = left.len();
    if 8 <= len && len <= 16 {
        return are_same_words(left, right, 8) & are_same_words(left, right, len);
    }
    compare_starts(left, right, len) == 0
}

/// Of the eight bytes before `end`.
#[inline(always)]
fn are_same_words(left: &[u8], right: &[u8], end: usize) -> bool
    requires { 8 ≤ end × end ≤ length left.now × end ≤ length right.now }
    ensures {
        result ≡ true
          ↔ ((i : ℕ) → end - 8 ≤ i → i < end → specs.hash.get_or left.now i 0 ≡ specs.hash.get_or right.now i 0)
    }
{
    read_word(left, end) == read_word(right, end)
}
