// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A fixed-capacity hash index from caller-hashed keys to `u32` ids, written by one thread (the
//! holder of its [`IndexWriter`]) and probed lock-free by any number of readers — the dedup
//! index of an interner whose entries live in an [`AppendVec`](crate::AppendVec).
//! Open addressing, linear probing, no deletion, no resizing: a slot is
//! written ONCE (Release) and read with Acquire. A slot may name an id whose table entry the
//! prober cannot see yet — the writer inserts as it interns, and publishes its table later —
//! so the prober confirms a candidate only against a table length IT acquired (antt's
//! `Terms::find_shared`): what it cannot see it treats as absent. "Full" is reported at a
//! load factor of one half, long before probing degrades. No `unsafe` here beyond
//! viewing the zeroed reservation as atomics.
//!
//! The slots lie in TIERS, each sixteen times the one before, but for the last, which has the whole
//! capacity and may be fewer times. The writer fills one to a half and goes on to the next, so the
//! pages that are written go by the entries and not by the capacity.

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use crate::reserve::{Region, ReserveError};

/// Slot layout: bit 63 set = occupied; bits 62..32 = 31 bits of the key's hash (a filter:
/// most non-matching slots are rejected without reading the table); bits 31..0 = the id.
const OCCUPIED: u64 = 1 << 63;

/// The slots of the first tier. (Few under Miri, so that its small tests reach the others.)
const FIRST_TIER: usize = if cfg!(miri) { 16 } else { 1 << 14 };

/// Where each tier of an index of `cap` slots begins, and its size.
fn tiers(cap: usize) -> impl Iterator<Item = (usize, usize)> {
    let next = move |&(at, size): &(usize, usize)| {
        (size < cap).then(|| (at.saturating_add(size), size.saturating_mul(16).min(cap)))
    };
    std::iter::successors(Some((0, FIRST_TIER.min(cap))), next)
}

pub struct AtomicIndex {
    slots: *const AtomicU64,
    /// a power of two
    cap: usize,
    /// of all tiers
    all_slots: usize,
    /// How many tiers are probed: the one that is being filled and those before it. It is stored before a tier's first slot, so whoever can see an entry sees its tier.
    in_use: AtomicUsize,
    _region: Region,
}

// SAFETY: the slots are atomics, read and written only through atomic operations; the region
// is owned and unmapped on drop after every Arc is gone.
unsafe impl Sync for AtomicIndex {}
// SAFETY: as above; nothing thread-affine.
unsafe impl Send for AtomicIndex {}

/// The one inserter of an [`AtomicIndex`] (not `Clone`; antt moves it, with the table
/// writers, into the session's one driver).
pub struct IndexWriter {
    index: Arc<AtomicIndex>,
    occupied: usize,
    /// the tier that is being filled, and its entries
    tier: (usize, usize),
    in_tier: usize,
}

/// The index holds half its capacity: inserting more would lengthen probes without bound.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IndexFull {
    pub cap: usize,
}

impl AtomicIndex {
    /// The slots of all tiers of an index whose capacity, a power of two, is `cap`.
    pub fn slots_for(cap: usize) -> usize {
        tiers(cap).fold(0, |all, (_, size)| all.saturating_add(size))
    }

    /// An empty index of `cap` slots (rounded up to a power of two, at least 16) and its smaller tiers, all of it
    /// committed up front (8 bytes a slot; zero pages stay shared until written).
    pub fn with_capacity(cap: usize) -> Result<(Arc<AtomicIndex>, IndexWriter), ReserveError> {
        let cap = cap
            .max(16)
            .checked_next_power_of_two()
            .ok_or(ReserveError::TooLarge)?;
        cap.checked_mul(16).ok_or(ReserveError::TooLarge)?;
        let all_slots = AtomicIndex::slots_for(cap);
        let bytes = all_slots * 8;
        let region = Region::reserve(bytes, std::mem::align_of::<AtomicU64>())?;
        region
            .ensure_writable(bytes)
            .map_err(|errno| ReserveError::CommitRefused { bytes, errno })?;
        let slots = region.start().cast::<AtomicU64>().as_ptr().cast_const();
        let index = Arc::new(AtomicIndex {
            slots,
            cap,
            all_slots,
            in_use: AtomicUsize::new(1),
            _region: region,
        });
        let writer = IndexWriter {
            index: Arc::clone(&index),
            occupied: 0,
            tier: (0, FIRST_TIER.min(cap)),
            in_tier: 0,
        };
        Ok((index, writer))
    }

    pub fn capacity(&self) -> usize {
        self.cap
    }

    #[inline]
    fn slot(&self, i: usize) -> &AtomicU64 {
        assert!(i < self.all_slots, "a slot past the index's capacity");
        // SAFETY: i < all_slots; the region holds so many AtomicU64s, page-aligned (so aligned for u64),
        // readable and writable since construction, zero-initialized by the kernel (a valid
        // AtomicU64), alive as long as self; all access is atomic, so sharing is sound.
        unsafe { &*self.slots.add(i) }
    }

    /// The id stored under `hash`, below `visible`, whose entry `is_it` accepts, if any.
    /// `visible` is a length of the entries' table the CALLER acquired (its snapshot, or what it
    /// wrote itself): a slot naming an id at or past it — written by a writer whose table the
    /// caller cannot yet read that far — is passed over without calling `is_it`, so `is_it` only
    /// ever reads entries the caller can read. It is called with candidates whose hash filter
    /// matches and compares the entry with the key.
    #[inline]
    pub fn find(&self, hash: u64, visible: u32, mut is_it: impl FnMut(u32) -> bool) -> Option<u32> {
        let tag = tag_of(hash);
        for (at, size) in tiers(self.cap).take(self.in_use.load(Ordering::Acquire)) {
            let mask = size - 1;
            let mut i = (hash as usize) & mask;
            // the writer keeps each tier at most half full, so an empty slot always ends the run
            for _ in 0..size {
                let s = self.slot(at + i).load(Ordering::Acquire);
                if s == 0 {
                    break;
                }
                if s & !0xFFFF_FFFF == tag && (s as u32) < visible && is_it(s as u32) {
                    return Some(s as u32);
                }
                i = (i + 1) & mask;
            }
        }
        None
    }
}

impl IndexWriter {
    /// Record `id` under `hash`. The caller has written `id`'s entry (published or not: see the
    /// module's note) and has checked, as the one writer, that the key is absent — the index does
    /// not dedup by itself, it cannot read keys.
    pub fn insert(&mut self, hash: u64, id: u32) -> Result<(), IndexFull> {
        let index = &*self.index;
        if self.occupied >= index.cap / 2 {
            return Err(IndexFull { cap: index.cap });
        }
        // (the last tier is never half full before the index is)
        if self.in_tier >= self.tier.1 / 2 {
            let next = index.in_use.fetch_add(1, Ordering::Release);
            self.tier = tiers(index.cap).nth(next).expect("the last has room");
            self.in_tier = 0;
        }
        let (at, mask) = (self.tier.0, self.tier.1 - 1);
        let mut i = (hash as usize) & mask;
        loop {
            let slot = index.slot(at + i);
            if slot.load(Ordering::Relaxed) == 0 {
                // whether a prober may read the ENTRY is decided by its own `visible` (a table
                // length it Acquired), not by this store; Release additionally orders the entry's
                // write before the slot's for a prober that confirms against it
                slot.store(tag_of(hash) | u64::from(id), Ordering::Release);
                self.occupied += 1;
                self.in_tier += 1;
                return Ok(());
            }
            i = (i + 1) & mask;
        }
    }

    /// Entries recorded.
    pub fn len(&self) -> usize {
        self.occupied
    }

    pub fn is_empty(&self) -> bool {
        self.occupied == 0
    }

    pub fn index(&self) -> &Arc<AtomicIndex> {
        &self.index
    }
}

/// The slot's upper word for `hash`: the occupied bit and 31 bits of the hash.
fn tag_of(hash: u64) -> u64 {
    OCCUPIED | ((hash >> 33) << 32)
}
