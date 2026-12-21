// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A log of every id that this process makes, so that a proof step can refuse two paths with one id.
//!
//! [`ItemId::child`] always ends and allocates nothing, so the log has a fixed size and takes no lock.

use super::{ItemId, hash_with};
use crate::IdVec;
use crate::item_index::probe;
use core::sync::SetOnce;
use limits::{ID_LOG_PROBES, ID_LOG_SLOTS, MAX_ID_LOG_WORDS};
use std::sync::atomic::Ordering::{Acquire, Relaxed, Release};
use std::sync::atomic::{AtomicU64, AtomicUsize};

/// An id, with the parent and the name that it was made from.
pub type Claim = (ItemId, (ItemId, IdVec<(), u8>));

static LOG: SetOnce<Log> = SetOnce::new();

/// Until this is called, making an id leaves no trace.
pub fn start_claims() {
    let _unused = LOG.set(Log::new());
}

#[derive(Clone, Copy)]
pub enum NoClaims {
    NotStarted,
    LogIsFull,
}

/// In no order, and with some repeats. No other thread may be making an id.
pub fn claims() -> Result<Vec<Claim>, NoClaims> {
    let log = LOG.get().ok_or(NoClaims::NotStarted)?;
    let words = log.written().ok_or(NoClaims::LogIsFull)?;

    let (mut rest, mut all) = (words.as_slice(), Vec::new());
    for _ in 0..words.len() {
        let Some((claim, after)) = split_claim(rest) else {
            break;
        };
        all.push(claim);
        rest = after;
    }
    Ok(all)
}

/// The first entry's claim, and the words after it.
fn split_claim(words: &[u64]) -> Option<(Claim, &[u64])> {
    let (&[parent, len], after) = words.split_first_chunk::<HEAD_WORDS>()?;
    let (packed, rest) = after.split_at_checked((len as usize).div_ceil(8))?;
    let name = unpacked(packed, len as usize);
    let id = ItemId::from_bits(hash_with(parent, &name));
    Some((
        (id, (ItemId::from_bits(parent), IdVec::from_vec(name))),
        rest,
    ))
}

fn unpacked(words: &[u64], len: usize) -> Vec<u8> {
    let mut bytes = Vec::new();
    for word in words {
        bytes.extend_from_slice(&word.to_le_bytes());
    }
    bytes.truncate(len);
    bytes
}

#[inline]
pub(super) fn claim(id: ItemId, parent: ItemId, name: &[u8]) {
    if let Some(log) = LOG.get() {
        log.add(id, Entry { parent, name });
    }
}

/// Its words are the parent, the name's length, and then the name.
#[derive(Clone, Copy)]
struct Entry<'a> {
    parent: ItemId,
    name: &'a [u8],
}

const HEAD_WORDS: usize = 2;

impl Entry<'_> {
    fn len(self) -> usize {
        self.name.len().div_ceil(8).saturating_add(HEAD_WORDS)
    }

    fn word(self, index: usize) -> u64 {
        match index.checked_sub(HEAD_WORDS) {
            None if index == 0 => self.parent.to_bits(),
            None => self.name.len() as u64,
            Some(later) => first_word(self.name.get(later.saturating_mul(8)..).unwrap_or(&[])),
        }
    }
}

/// With zeros after the last byte.
fn first_word(bytes: &[u8]) -> u64 {
    let (mut word, len) = ([0u8; 8], bytes.len().min(8));
    word[..len].copy_from_slice(&bytes[..len]);
    u64::from_le_bytes(word)
}

#[derive(Drop)]
struct Log {
    words: Vec<AtomicU64>,
    /// It goes on counting once the words are full.
    len: AtomicUsize,
    /// Where entries start, by their ids. They only save writing an entry again, so a race may lose one.
    starts: Vec<AtomicUsize>,
}

const NO_START: usize = !0;

impl Log {
    fn new() -> Self {
        let mut words = Vec::with_capacity(MAX_ID_LOG_WORDS);
        'words: for _ in 0..MAX_ID_LOG_WORDS {
            words.push(AtomicU64::new(0));
        }
        let mut starts = Vec::with_capacity(ID_LOG_SLOTS);
        'starts: for _ in 0..ID_LOG_SLOTS {
            starts.push(AtomicUsize::new(NO_START));
        }
        let len = AtomicUsize::new(0);
        Log { words, len, starts }
    }

    #[inline(never)]
    fn add(&self, id: ItemId, entry: Entry<'_>) {
        for attempt in 0..ID_LOG_PROBES {
            if let Some(slot) = self.starts.get(probe(ID_LOG_SLOTS, id, attempt)) {
                let start = slot.load(Acquire);
                if start == NO_START {
                    return slot.store(self.append(entry), Release);
                } else if self.has_at(start, entry) {
                    return;
                }
            }
        }
        self.append(entry);
    }

    fn has_at(&self, start: usize, entry: Entry<'_>) -> bool {
        for index in 0..entry.len() {
            let word = self.words.get(start.saturating_add(index));
            if !matches!(word, Some(it) if it.load(Relaxed) == entry.word(index)) {
                return false;
            }
        }
        true
    }

    /// Returns where it starts.
    fn append(&self, entry: Entry<'_>) -> usize {
        let start = self.len.fetch_add(entry.len(), Relaxed);
        for index in 0..entry.len() {
            if let Some(word) = self.words.get(start.saturating_add(index)) {
                word.store(entry.word(index), Relaxed);
            }
        }
        start
    }

    fn written(&self) -> Option<Vec<u64>> {
        let mut all = Vec::new();
        for word in self.words.get(..self.len.load(Relaxed))? {
            all.push(word.load(Relaxed));
        }
        Some(all)
    }
}
