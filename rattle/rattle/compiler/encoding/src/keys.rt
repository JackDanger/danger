// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rising keys that stay in their file, with an index that is probed in place.

ghost { use Rattle.encoding.specs.Keys as spec };
ghost { from RattleLemmas.Options use IfSome };
ghost { from native.List use get_elem? as slice_get, get_or };

use crate::Words;
use crate::words::word_in;

const HALF: u64 = 1 << 32;

/// The keys, and the buckets' starts.
pub type Columns = (Words, Words);

/// A key is a hash, so its first bits say nearly where it is. It may come several times. If the columns
/// aren't those of [`Keys::columns`], a search may miss some.
#[derive(Drop)]
pub struct Keys {
    keys: Words,
    /// The position of the first key in each bucket, or else in a later one, and then the count.
    starts: Words,
}

impl Keys {
    /// For fewer than 2^32 keys that don't fall, with about this many in a bucket.
    pub fn columns(keys: &[u64], per_bucket: usize) -> Columns
        ensures keys { result.0 ≡ keys.now }
        ensures starts {
            length keys.now < 2 ^ 32
            → spec.NeverFall keys.now
            → (at : ℕ) → at < length keys.now → spec.IsInBucket keys.now result.1 at
        }
    {
        let words = keys.len() / per_bucket.max(1) / 2 + 1;
        let (mut starts, mut position) = (Vec::with_capacity(words), 0);
        for word in 0..words {
            let low = first_from(keys, position, words, word * 2);
            position = first_from(keys, low, words, word * 2 + 1);
            starts.push(
                (position as u64)
                    .wrapping_mul(HALF)
                    .wrapping_add(low as u64),
            );
        }
        (Words::of(keys), Words::of(&starts))
    }

    pub fn new(columns: Columns) -> Self
        ensures { (result.keys ≡ columns.0) × (result.starts ≡ columns.1) }
    {
        let (keys, starts) = columns;
        Keys { keys, starts }
    }

    pub fn none() -> Self
        ensures { length result.keys ≡ 0 }
    {
        Keys::new((Words::of(&[]), Words::of(&[])))
    }

    /// The same keys, in the same file.
    pub fn share(&self) -> Self
        ensures { result ≡ self.now }
    {
        Keys::new((self.keys.share(), self.starts.share()))
    }

    pub fn is_same_as(&self, other: &Keys) -> bool
        ensures { result ≡ true → self.now ≡ other.now }
    {
        self.keys.is_same_as(&other.keys) && self.starts.is_same_as(&other.starts)
    }

    /// Whether a search finds none of those, if both rise.
    pub fn lacks_all(&self, other: &Keys) -> bool
        ensures {
            result ≡ true
            → spec.Rise self.now.keys (length self.now.keys)
            → spec.Rise other.now.keys (length other.now.keys)
            → spec.Lacks self.now.keys self.now.starts other.now.keys
        }
    {
        let (these, those) = (self.keys.rows(), other.keys.rows());
        let (own, others) = (self.len(), other.len());
        let (mut this, mut that) = (0, 0);
        'merge: while this < own && that < others {
            let (a, b) = (word_in(these, this), word_in(those, that));
            if a == b {
                return false;
            }
            this += (a < b) as usize;
            that += (b < a) as usize;
        }
        true
    }

    /// The last position that has the key.
    #[inline(always)]
    pub fn position(&self, key: u64) -> Option<usize>
        ensures value { result ≡ spec.position_of self.now.keys self.now.starts key }
        ensures within { IfSome result λ it. it < length self.now.keys }
        ensures small { IfSome result λ it. it < 2 ^ 61 }
    {
        let (start, mut end) = self.range(key);
        while end > start {
            end -= 1;
            if self.keys.get(end) == key {
                return Some(end);
            }
        }
        None
    }

    /// The keys, in the same file.
    pub fn words(&self) -> Words
        ensures { result ≡ self.now.keys }
    {
        self.keys.share()
    }

    #[inline(always)]
    pub fn len(&self) -> usize
        ensures value { result ≡ length self.now.keys }
        ensures small { result < 2 ^ 61 }
    {
        self.keys.len()
    }

    #[inline(always)]
    pub fn get(&self, position: usize) -> u64
        requires { position < length self.now.keys }
        ensures { slice_get self.now.keys position ≡ Some result }
    {
        self.keys.get(position)
    }

    /// The positions at which the key may be.
    #[inline(always)]
    pub fn range(&self, key: u64) -> (usize, usize)
        ensures value {
            let bucket = spec.bucket_of (length self.now.starts) key in
            let start = spec.start_of self.now.keys self.now.starts in
            result ≡ (start bucket, start (bucket + 1))
        }
        ensures within { (result.0 ≤ length self.now.keys) × (result.1 ≤ length self.now.keys) }
        ensures small { result.1 < 2 ^ 61 }
    {
        let bucket = bucket_in(self.starts.len(), key);
        (self.start_of(bucket), self.start_of(bucket + 1))
    }

    /// The first position that has the key, and the end of those.
    #[inline]
    pub fn find(&self, key: u64) -> (usize, usize)
        ensures inside { (result.0 ≤ result.1) × (result.1 ≤ length self.now.keys) }
        ensures keyed {
            (at : ℕ) → result.0 ≤ at → at < result.1 → slice_get self.now.keys at ≡ Some key
        }
        ensures exact {
            spec.FindsAll self.now.keys self.now.starts
            → (at : ℕ) → at < length self.now.keys → get_or self.now.keys at 0 ≡ key
            → result ≡ (at, at + 1)
        }
        ensures complete {
            spec.NeverFall self.now.keys
            → (at : ℕ) → at < length self.now.keys → spec.IsInBucket self.now.keys self.now.starts at
            → get_or self.now.keys at 0 ≡ key
            → (result.0 ≤ at) × (at < result.1)
        }
    {
        let (start, end) = self.range(key);
        let first = self.skip(start, end, key);
        (first, self.pass(first, end, key))
    }

    /// Whether the keys are distinct, and a search finds each one.
    pub fn finds_all(&self) -> bool
        ensures { result ≡ true → spec.FindsAll self.now.keys self.now.starts }
    {
        let (keys, words) = (self.keys.rows(), self.starts.len());
        let (mut at, mut least, mut start) = (0, 0, self.start_of(0));
        'buckets: for bucket in 0..words.min(0x7fff_ffff) * 2 {
            let end = self.start_of(bucket + 1);
            if at < start && at < end {
                return false;
            }
            'keys: while at < end {
                let key = word_in(keys, at);
                if key < least || key == u64::MAX || bucket_in(words, key) != bucket {
                    return false;
                }
                (at, least) = (at + 1, key + 1);
            }
            start = end;
        }
        at == self.len()
    }

    #[inline(always)]
    fn start_of(&self, bucket: usize) -> usize
        ensures value { result ≡ spec.start_of self.now.keys self.now.starts bucket }
        ensures within { result ≤ length self.now.keys }
        ensures small { result < 2 ^ 61 }
    {
        let word = if bucket / 2 < self.starts.len() {
            self.starts.get(bucket / 2)
        } else {
            u64::MAX
        };
        let start = if bucket % 2 == 0 {
            word % HALF
        } else {
            word / HALF
        };
        (start as usize).min(self.keys.len())
    }

    /// The first position from `start` on whose key isn't less.
    #[inline]
    fn skip(&self, start: usize, end: usize, key: u64) -> usize
        requires { end ≤ length self.now.keys }
        ensures inside { (result ≤ end) × (start ≤ end → start ≤ result) }
        ensures before { (at : ℕ) → start ≤ at → at < result → get_or self.now.keys at 0 < key }
        ensures stops { result < end → key ≤ get_or self.now.keys result 0 }
    {
        for at in start..end {
            if self.keys.get(at) >= key {
                return at;
            }
        }
        end
    }

    /// The first position from `start` on that has another key.
    #[inline]
    fn pass(&self, start: usize, end: usize, key: u64) -> usize
        requires { (start ≤ end) × (end ≤ length self.now.keys) }
        ensures inside { (start ≤ result) × (result ≤ end) }
        ensures keyed {
            (at : ℕ) → start ≤ at → at < result → slice_get self.now.keys at ≡ Some key
        }
        ensures stops { result < end → ¬ (get_or self.now.keys result 0 ≡ key) }
    {
        for at in start..end {
            if self.keys.get(at) != key {
                return at;
            }
        }
        end
    }
}

/// The first position whose key is in this bucket or a later one.
fn first_from(keys: &[u64], start: usize, words: usize, bucket: usize) -> usize
    requires { (start ≤ length keys.now) × spec.AreBefore keys.now words bucket start }
    ensures { spec.Splits keys.now words bucket result }
{
    for at in start..keys.len() {
        if bucket_in(words, keys[at]) >= bucket {
            return at;
        }
    }
    keys.len()
}

/// With this many words of starts.
#[inline(always)]
fn bucket_in(words: usize, key: u64) -> usize
    ensures value { result ≡ spec.bucket_of words key }
    ensures small { result < 2 ^ 32 }
{
    let buckets = (words.min(0x7fff_ffff) * 2).saturating_sub(1) as u64;
    ((key / HALF).wrapping_mul(buckets) / HALF) as usize
}
