// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A small index of a list that is sorted by id.

ghost { from Rattle.base.specs.Buckets use bucket_of, start_of };
ghost { from RattleLemmas.Quantifiers use All };

use crate::ItemId;

/// Ids are evenly spread, so their first bits say nearly where they are. If the list isn't sorted, this
/// may miss some.
#[derive(Drop)]
pub struct Buckets {
    /// The position of the first id in each bucket, or else in a later one.
    starts: Vec<usize>,
    count: usize,
    ghost are_within: { All (λ it. it ≤ count) starts },
}

impl Buckets {
    /// For a list of this length.
    pub fn new(len: usize) -> Self
        ensures { result.count ≡ len }
    {
        Buckets {
            starts: Vec::with_capacity(len),
            count: len,
        }
    }

    /// The same as adding each id to a new one, if they rise.
    pub fn of(ids: &[ItemId]) -> Self
        ensures { result.count ≡ length ids.now }
    {
        let count = ids.len();
        let mut starts = vec![count; count];
        for later in 0..count {
            let position = count - 1 - later;
            starts[bucket_of(count, ids[position])] = position;
        }

        // An empty bucket starts where the next does.
        let mut next = count;
        for earlier in 0..count {
            let bucket = count - 1 - earlier;
            next = next.min(starts[bucket]);
            starts[bucket] = next;
        }
        Buckets { starts, count }
    }

    /// Call this for each id, in order.
    #[inline]
    pub fn add(&mut self, position: usize, id: ItemId)
        requires { position < self.old.count }
        ensures { self.new.count ≡ self.old.count }
    {
        let last = bucket_of(self.count, id);
        for _bucket in self.starts.len()..last.saturating_add(1) {
            self.starts.push(position);
        }
    }

    /// The positions at which the id may be.
    #[inline]
    pub fn range(&self, id: ItemId) -> (usize, usize)
        ensures value {
            let bucket = bucket_of self.now.count id in
            let start = start_of self.now.starts self.now.count in
            result ≡ (start bucket, start (bucket + 1))
        }
        ensures within { result.1 ≤ self.now.count }
    {
        let bucket = bucket_of(self.count, id);
        (self.start_of(bucket), self.start_of(bucket + 1))
    }

    #[inline]
    fn start_of(&self, bucket: usize) -> usize
        ensures value { result ≡ start_of self.now.starts self.now.count bucket }
        ensures within { result ≤ self.now.count }
    {
        match self.starts.as_slice().get(bucket) {
            Some(start) => *start,
            None => self.count,
        }
    }
}

#[inline]
fn bucket_of(count: usize, id: ItemId) -> usize
    ensures value { result ≡ bucket_of count id }
    ensures small { result < 0x1_0000_0000 }
    ensures within { 0 < count → result < count }
{
    // With no more buckets than this, the product fits, and a later id has no earlier bucket.
    let buckets = count.min(0xffff_ffff) as u64;
    ((id.to_bits() / 0x1_0000_0000).wrapping_mul(buckets) / 0x1_0000_0000) as usize
}
