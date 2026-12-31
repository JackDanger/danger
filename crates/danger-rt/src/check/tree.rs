//! Every state kept, as a tree of shared blocks (the collapse compression of SPIN and LTSmin).
//!
//! A row of words is cut into blocks of [`LEAF`] words, and the blocks are the leaves of a tree. Each
//! distinct block is kept once, and so is each distinct node, which is the numbers of its [`WIDE`]
//! children. A tree has a power of two of leaves, so its root may have only two. Two states are the
//! same exactly when their roots are, since a number names one block or one node and nothing else. A
//! step changes few blocks, so a new state adds a node or two to the ones it shares with all the
//! others, where a row of its own takes hundreds of bytes.
//!
//! A row has as many leaves as it needs, so a state wider than all before leaves their trees as they
//! are. A root says how many it has: its height is in bits of its children's numbers that no other node
//! uses, so a root is of one row whatever the heights.
//!
//! Every thread that expands states adds the trees of their steps ([`Reading::add`]). Two that add the
//! same block or node meet at the same free slot of its table, and the one that comes second takes the
//! number of the first. So a number says nothing of the order of the search, which names its states by
//! numbers of their own ([`Index`]). Nothing kept ever changes, and a table names a block or a node only
//! once its words are there. To make room a thread waits until no other reads.
//!
//! The nodes below the root are shared only as far as the words below them take the same values together.
//! So once a search has many states, it learns from the first of them which words change together
//! ([`Shared::better_order`]), and goes on with a tree whose leaves have the words in that order.

use super::memory;
use super::order::{Order, Sample, FEW, LEAF_BYTES, NODE_BYTES, PAIR_BYTES};
use std::collections::HashSet;
use std::ops::Range;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, RwLock, RwLockReadGuard};

/// The words of a leaf.
pub(super) const LEAF: usize = 4;

/// The children of a node, except of a root that has two.
const WIDE: usize = 4;

/// The numbers of a node's children, two to a word.
const NODE: usize = WIDE / 2;

/// No child.
const NONE: u32 = u32::MAX;

/// Every number of a block or a node is less than this. A root's height goes in the two bits above it,
/// of the first two children, which every root has. Keeping bit 0..30 strictly below all-ones ensures
/// `!pair` is never zero for any valid pair (internal or root).
const NUMBERS: u32 = (1 << 30) - 1;

/// Set in a root that is a node: a row of one leaf has its block for a root.
const TALL: u32 = 1 << 31;

/// The bit of the number of a root of two children, which are numbered apart from all other nodes: one
/// word says both, and most states of a tree of 2, 8 or 32 leaves need no more of their own.
const PAIR: u32 = 1 << 30;

/// The most leaves a tree has, as the two children hold no more of its height.
const MOST_LEAVES: usize = 1 << 15;

/// How many words a chunk of [`Chunks`] holds: 1 MiB, a whole number of leaves.
const CHUNK: usize = 1 << 17;

/// How many numbers a thread takes at a time for the blocks or the nodes that it adds: a chunk holds a
/// whole number of times as many.
const TAKE: usize = 64;

/// How many roots a part of [`Index`] names.
const NAMED: usize = 1 << 16;

/// There is no room for one more until the tree grows.
#[derive(Debug)]
struct Short;

/// Words kept in chunks that never move, so that adding to them never copies what is there or asks
/// for as much room again.
struct Chunks {
    chunks: Vec<Vec<AtomicU64>>,
    len: AtomicUsize,
}

impl Chunks {
    fn new() -> Self {
        Chunks { chunks: Vec::new(), len: AtomicUsize::new(0) }
    }

    fn len(&self) -> usize {
        self.len.load(Ordering::Relaxed)
    }

    /// The `N` words from `at`, where `N` divides `CHUNK` and `at` is a multiple of it.
    #[inline]
    fn get<const N: usize>(&self, at: usize) -> Option<[u64; N]> {
        let words: &[AtomicU64; N] = self.chunks.get(at / CHUNK)?.get(at % CHUNK..at % CHUNK + N)?.try_into().ok()?;
        Some(std::array::from_fn(|k| words[k].load(Ordering::Relaxed)))
    }

    fn is_full(&self) -> bool {
        self.len() == self.chunks.len() * CHUNK
    }

    /// The next numbers for things of `each` words, which the caller alone then has. None if there is no
    /// room.
    fn take(&self, each: usize) -> Option<Range<u32>> {
        let room = self.chunks.len() * CHUNK;
        let mut len = self.len();
        while len < room {
            match self.len.compare_exchange_weak(len, len + TAKE * each, Ordering::Relaxed, Ordering::Relaxed) {
                Ok(_) => return Some((len / each) as u32..(len / each + TAKE) as u32),
                Err(now) => len = now,
            }
        }
        None
    }

    /// Sets the words from `at`, whose number the caller has taken and no table names yet.
    #[inline]
    fn set<const N: usize>(&self, at: usize, words: &[u64; N]) {
        let kept = &self.chunks[at / CHUNK][at % CHUNK..][..N];
        kept.iter().zip(words).for_each(|(kept, word)| kept.store(*word, Ordering::Relaxed));
    }

    /// Makes room if there is none.
    fn grow(&mut self, may_take: fn(u64) -> bool) -> bool {
        if !self.is_full() {
            return true;
        }
        let mut chunk = Vec::new();
        if !may_take(CHUNK as u64 * 8) || chunk.try_reserve_exact(CHUNK).is_err() || self.chunks.try_reserve(1).is_err() {
            return false;
        }
        chunk.resize_with(CHUNK, || AtomicU64::new(0));
        self.chunks.push(chunk);
        true
    }

    fn bytes(&self) -> usize {
        self.chunks.len() * CHUNK * 8
    }
}

/// How many parts a table is cut into, by the low bits of the hash. Each part grows on its own, so
/// a table never asks for twice its size at once.
const SHARDS: usize = 64;

/// A table from a key's hash to the number of what it names, in `SHARDS` parts.
struct Table {
    shards: Vec<Shard>,
    /// How many slots of each part are taken, apart from what every search reads.
    taken: Vec<Taken>,
}

#[repr(align(64))]
struct Taken(AtomicUsize);

impl Table {
    fn new() -> Self {
        Table { shards: (0..SHARDS).map(|_| Shard::new()).collect(), taken: (0..SHARDS).map(|_| Taken(AtomicUsize::new(0))).collect() }
    }

    #[inline]
    fn shard(hash: u64) -> usize {
        hash as usize % SHARDS
    }

    /// The number that `same` says is of what hashes to `hash`, or else the one that `next` gives it, and
    /// whether that is so. `next` is asked once at most, and gives None if there is no room.
    #[inline]
    fn find_or_add(&self, hash: u64, same: impl Fn(u32) -> bool, next: impl FnOnce() -> Option<u32>) -> Result<(u32, bool), Short> {
        let shard = &self.shards[Self::shard(hash)];
        let tag = hash >> 32;
        let mut at = shard.start(tag);
        let mut next = Some(next);
        let mut new = 0;
        loop {
            let mut slot = shard.slots[at].load(Ordering::Acquire);
            if slot == 0 {
                if let Some(next) = next.take() {
                    if shard.is_full(self.taken[Self::shard(hash)].0.load(Ordering::Relaxed)) {
                        return Err(Short);
                    }
                    new = next().ok_or(Short)?;
                }
                match shard.slots[at].compare_exchange(0, tag << 32 | (new as u64 + 1), Ordering::Release, Ordering::Acquire) {
                    Ok(_) => {
                        self.taken[Self::shard(hash)].0.fetch_add(1, Ordering::Relaxed);
                        return Ok((new, true));
                    }
                    // Another thread took the slot first, maybe for the same.
                    Err(taken) => slot = taken,
                }
            }
            let number = (slot as u32).wrapping_sub(1);
            if slot >> 32 == tag && same(number) {
                return Ok((number, false));
            }
            at = shard.after(at);
        }
    }

    /// Makes room in each part that has none, and in those that soon have none, as all fill alike.
    /// What may grow is asked of the budget on this thread, which alone grows the tree; the parts are
    /// then made over on as many threads as there are, each with parts of its own.
    fn grow(&mut self, may_take: fn(u64) -> bool) -> bool {
        let sizes: Vec<Option<usize>> = self.shards.iter().zip(&self.taken).map(|(shard, taken)| {
            let taken = taken.0.load(Ordering::Relaxed);
            if !shard.is_nearly_full(taken) {
                return None;
            }
            let had = shard.slots.len();
            let size = if had < 4096 { had * 2 } else { had + had / 4 };
            (size <= u32::MAX as usize && may_take((size - had) as u64 * 8)).then_some(size)
        }).collect();
        let work: Vec<usize> = sizes.iter().enumerate().filter_map(|(s, &size)| size.map(|_| s)).collect();
        let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).min(SHARDS);
        let mut grown: Vec<bool> = vec![false; SHARDS];
        if work.len() < 2 || threads < 2 {
            for &s in &work {
                grown[s] = self.shards[s].regrow(sizes[s].expect("a part that may grow"));
            }
        } else {
            let mut shards: Vec<Option<&mut Shard>> = self.shards.iter_mut().map(Some).collect();
            let results: Vec<Vec<(usize, bool)>> = std::thread::scope(|scope| {
                let per = work.len().div_ceil(threads);
                let parts: Vec<_> = work
                    .chunks(per.max(1))
                    .map(|part| {
                        let mine: Vec<(usize, &mut Shard, usize)> = part.iter().map(|&s| (s, shards[s].take().expect("each part goes to one thread"), sizes[s].expect("a part that may grow"))).collect();
                        scope.spawn(move || mine.into_iter().map(|(s, shard, size)| (s, shard.regrow(size))).collect::<Vec<_>>())
                    })
                    .collect();
                parts.into_iter().map(|part| part.join().expect("a thread that made its parts over")).collect()
            });
            for (s, ok) in results.into_iter().flatten() {
                grown[s] = ok;
            }
        }
        self.shards.iter().zip(&self.taken).zip(&sizes).enumerate().all(|(s, ((shard, taken), size))| {
            let taken = taken.0.load(Ordering::Relaxed);
            match size {
                None => !shard.is_nearly_full(taken) || !shard.is_full(taken),
                Some(_) => grown[s] || !shard.is_full(taken),
            }
        })
    }

    fn bytes(&self) -> usize {
        self.shards.iter().map(|shard| shard.slots.capacity() * 8).sum()
    }
}

/// A part of a table. A slot holds the number plus one in its low half and the hash's high half, its
/// tag, above it; zero is empty. The tag also says where in the part a number goes, so a part grows
/// from its slots alone, in one pass that reads no block or node, and need not double to do it.
struct Shard {
    slots: Vec<AtomicU64>,
}

#[inline]
fn is_full(slots: usize, taken: usize) -> bool {
    (taken + 1) * 4 > slots * 3
}

fn is_nearly_full(slots: usize, taken: usize) -> bool {
    (taken + 1) * 64 > slots * 47
}

/// As [`Slim::start`], of a shard one thread has to itself.
#[inline]
fn start_in(bits: u32, hash: u64, slots: usize) -> (usize, u32) {
    ((((hash >> 32) * slots as u64) >> 32) as usize, ((hash >> 6) as u32) << bits)
}

/// Puts a number in a free slot of a shard one thread has to itself. No other has the same node, so
/// it need not wait for one slot before it goes on to the next, as an exchange would.
#[inline]
fn put_in(slots: &mut [AtomicU32], bits: u32, hash: u64, number: u32) {
    let (mut at, tag) = start_in(bits, hash, slots.len());
    while *slots[at].get_mut() != 0 {
        at = if at + 1 == slots.len() { 0 } else { at + 1 };
    }
    *slots[at].get_mut() = tag | (number + 1);
}

fn empty(size: usize) -> Option<Vec<AtomicU64>> {
    let mut slots = Vec::new();
    slots.try_reserve_exact(size).ok()?;
    slots.resize_with(size, || AtomicU64::new(0));
    Some(slots)
}

impl Shard {
    /// Large enough that a part that is not full has a free slot for each of 256 threads.
    fn new() -> Self {
        Shard { slots: (0..1024).map(|_| AtomicU64::new(0)).collect() }
    }

    /// The slot at which a tag's search starts.
    #[inline]
    fn start(&self, tag: u64) -> usize {
        ((tag * self.slots.len() as u64) >> 32) as usize
    }

    #[inline]
    fn after(&self, at: usize) -> usize {
        if at + 1 == self.slots.len() { 0 } else { at + 1 }
    }

    #[inline]
    fn is_full(&self, taken: usize) -> bool {
        is_full(self.slots.len(), taken)
    }

    fn is_nearly_full(&self, taken: usize) -> bool {
        is_nearly_full(self.slots.len(), taken)
    }

    #[inline]
    fn put(&mut self, slot: u64) {
        let mut at = self.start(slot >> 32);
        while *self.slots[at].get_mut() != 0 {
            at = self.after(at);
        }
        *self.slots[at].get_mut() = slot;
    }

    /// Makes the part `size` slots, keeping its numbers. False if there is no room for the slots.
    fn regrow(&mut self, size: usize) -> bool {
        let Some(slots) = empty(size) else { return false };
        let old = std::mem::replace(&mut self.slots, slots);
        old.into_iter().map(AtomicU64::into_inner).filter(|&slot| slot != 0).for_each(|slot| self.put(slot));
        true
    }
}

/// A table for the numbers of nodes, which are many and quick to read again. A slot holds a number plus one
/// in its low `bits`, and as much of the hash as fits above it; zero is empty. A slot does not say where it
/// goes in a larger table, so the table grows from the nodes themselves, in the order of their numbers.
struct Slim {
    shards: Vec<Vec<AtomicU32>>,
    taken: Vec<Taken>,
    bits: u32,
}

impl Slim {
    fn new() -> Self {
        let shard = || (0..1024).map(|_| AtomicU32::new(0)).collect();
        // As many bits as the numbers of one chunk need.
        Slim { shards: (0..SHARDS).map(|_| shard()).collect(), taken: (0..SHARDS).map(|_| Taken(AtomicUsize::new(0))).collect(), bits: CHUNK.ilog2() + 1 }
    }

    /// The slot at which a search starts, and what a slot of this hash has above the number.
    #[inline]
    fn start(&self, hash: u64, slots: usize) -> (usize, u32) {
        start_in(self.bits, hash, slots)
    }

    /// As [`Table::find_or_add`].
    #[inline]
    fn find_or_add(&self, hash: u64, same: impl Fn(u32) -> bool, next: impl FnOnce() -> Option<u32>) -> Result<(u32, bool), Short> {
        let shard = Table::shard(hash);
        let (slots, taken) = (&self.shards[shard], &self.taken[shard].0);
        if slots.is_empty() {
            return Err(Short);
        }
        let (mut at, tag) = self.start(hash, slots.len());
        let mut next = Some(next);
        let mut new = 0;
        loop {
            let mut slot = slots[at].load(Ordering::Acquire);
            if slot == 0 {
                if let Some(next) = next.take() {
                    if is_full(slots.len(), taken.load(Ordering::Relaxed)) {
                        return Err(Short);
                    }
                    new = next().ok_or(Short)?;
                }
                match slots[at].compare_exchange(0, tag | (new + 1), Ordering::Release, Ordering::Acquire) {
                    Ok(_) => {
                        taken.fetch_add(1, Ordering::Relaxed);
                        return Ok((new, true));
                    }
                    Err(theirs) => slot = theirs,
                }
            }
            let number = (slot & ((1 << self.bits) - 1)) - 1;
            if (slot ^ tag) >> self.bits == 0 && same(number) {
                return Ok((number, false));
            }
            at = if at + 1 == slots.len() { 0 } else { at + 1 };
        }
    }

    /// Makes room where there is none, or soon none, for numbers less than `most`. `hash` gives the hash of each
    /// number less than `len` that is in use. The old slots go before the new ones come.
    fn grow(&mut self, may_take: fn(u64) -> bool, most: usize, len: usize, hash: impl Fn(u32) -> Option<u64> + Sync) -> bool {
        let taken: Vec<usize> = self.taken.iter().map(|taken| taken.0.load(Ordering::Relaxed)).collect();
        let mut sizes: Vec<usize> = self.shards.iter().zip(&taken).map(|(slots, &taken)| match slots.len() {
            had if !is_nearly_full(had, taken) => had,
            had if had < 4096 => had * 2,
            had => had + had / 2,
        }).collect();
        let more = sizes.iter().sum::<usize>() - self.shards.iter().map(Vec::len).sum::<usize>();
        let fits = most < 1 << self.bits;
        let grown = more == 0 || may_take(more as u64 * 4);
        if !grown {
            sizes = self.shards.iter().map(Vec::len).collect();
        }
        let has_room = sizes.iter().zip(&taken).all(|(&size, &taken)| !is_full(size, taken));
        // Numbers that need more bits need no more room.
        if fits && (more == 0 || !grown) {
            return has_room;
        }
        self.shards.iter_mut().for_each(|slots| *slots = Vec::new());
        self.bits = (most * 2).ilog2().min(30) + 1;
        let mut shards = Vec::with_capacity(SHARDS);
        for size in sizes {
            let mut slots: Vec<AtomicU32> = Vec::new();
            if slots.try_reserve_exact(size).is_err() {
                // With no slots at all it finds and adds nothing, so no node gets a second number.
                return false;
            }
            slots.resize_with(size, || AtomicU32::new(0));
            shards.push(slots);
        }
        self.shards = shards;
        let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).min(SHARDS);
        if len < 1 << 16 || threads < 2 {
            let mut batch = Vec::with_capacity(BATCH);
            for first in (0..len as u32).step_by(BATCH) {
                batch.clear();
                batch.extend((first..(first + BATCH as u32).min(len as u32)).filter_map(|number| Some((hash(number)?, number))));
                // Most slots are far from the processor. Read one after the other with nothing between them, they
                // come at the same time.
                std::hint::black_box(batch.iter().fold(0, |all, &(hash, _)| {
                    let slots = &self.shards[Table::shard(hash)];
                    all | slots[self.start(hash, slots.len()).0].load(Ordering::Relaxed)
                }));
                batch.iter().for_each(|&(hash, number)| self.put(hash, number));
            }
        } else {
            self.rehash(len, &hash, threads);
        }
        has_room
    }

    /// Puts every number less than `len` that is in use in its slot, `threads` at a time: each pass
    /// hashes a window of numbers on all of them, then each has some shards to itself. A window's
    /// buckets take a few pages a shard, so the passes need no room to speak of.
    fn rehash(&mut self, len: usize, hash: &(impl Fn(u32) -> Option<u64> + Sync), threads: usize) {
        const WINDOW: usize = 1 << 21;
        let bits = self.bits;
        for first in (0..len).step_by(WINDOW) {
            let last = (first + WINDOW).min(len);
            let buckets: Vec<Vec<Vec<(u64, u32)>>> = std::thread::scope(|scope| {
                let parts: Vec<_> = (0..threads)
                    .map(|t| {
                        let (lo, hi) = (first + (last - first) * t / threads, first + (last - first) * (t + 1) / threads);
                        scope.spawn(move || {
                            let mut mine: Vec<Vec<(u64, u32)>> = (0..SHARDS).map(|_| Vec::new()).collect();
                            for number in lo as u32..hi as u32 {
                                if let Some(hash) = hash(number) {
                                    mine[Table::shard(hash)].push((hash, number));
                                }
                            }
                            mine
                        })
                    })
                    .collect();
                parts.into_iter().map(|part| part.join().unwrap()).collect()
            });
            let mut shards: Vec<Option<&mut Vec<AtomicU32>>> = self.shards.iter_mut().map(Some).collect();
            std::thread::scope(|scope| {
                for t in 0..threads {
                    let mine: Vec<(usize, &mut Vec<AtomicU32>)> = (t..SHARDS).step_by(threads).map(|s| (s, shards[s].take().expect("each shard goes to one thread"))).collect();
                    let buckets = &buckets;
                    scope.spawn(move || {
                        for (s, slots) in mine {
                            for one in buckets.iter() {
                                for &(hash, number) in &one[s] {
                                    put_in(slots, bits, hash, number);
                                }
                            }
                        }
                    });
                }
            });
        }
    }

    /// Whether a slot has the bits for a number.
    #[inline]
    fn holds(&self, number: u32) -> bool {
        (number + 1) >> self.bits == 0
    }

    /// Puts a number in a free slot. No other has the same node. This thread has the table to itself, so
    /// it need not wait for one slot before it goes on to the next, as an exchange would.
    #[inline]
    fn put(&mut self, hash: u64, number: u32) {
        let shard = Table::shard(hash);
        let (mut at, tag) = self.start(hash, self.shards[shard].len());
        let slots = &mut self.shards[shard];
        while *slots[at].get_mut() != 0 {
            at = if at + 1 == slots.len() { 0 } else { at + 1 };
        }
        *slots[at].get_mut() = tag | (number + 1);
    }

    fn bytes(&self) -> usize {
        self.shards.iter().map(|slots| slots.capacity() * 4).sum()
    }
}

/// How many nodes go into a larger table at a time.
const BATCH: usize = 64;

/// Whether two leaves hold the same words: in line, as a call to `bcmp` costs more.
#[inline]
fn same_leaf(a: &[u64], b: &[u64]) -> bool {
    let (a, b): (&[u64; LEAF], &[u64; LEAF]) = (a.try_into().expect("a leaf"), b.try_into().expect("a leaf"));
    a.iter().zip(b).fold(0, |differ, (x, y)| differ | (x ^ y)) == 0
}

#[inline]
fn mix(x: u64) -> u64 {
    let x = (x ^ (x >> 32)).wrapping_mul(0xd6e8_feb8_6659_fd93);
    let x = (x ^ (x >> 32)).wrapping_mul(0xd6e8_feb8_6659_fd93);
    x ^ (x >> 32)
}

#[inline]
fn hash_block(block: &[u64]) -> u64 {
    let mut h = 0x9e37_79b9_7f4a_7c15u64;
    for pair in block.chunks(2) {
        let (a, b) = (pair[0], pair.get(1).copied().unwrap_or(0));
        let full = ((h ^ a) as u128).wrapping_mul((b ^ 0x2545_f491_4f6c_dd1d) as u128);
        h = (full as u64) ^ ((full >> 64) as u64) ^ h.rotate_left(29);
    }
    mix(h)
}

/// What a root of `leaves` leaves has on top of its children's numbers, which no other node has.
#[inline]
fn height(leaves: usize) -> u64 {
    let height = u64::from(leaves.ilog2());
    (height & 3) << 62 | (height >> 2) << 30
}

#[inline]
fn node_of(children: &[u32]) -> [u64; NODE] {
    let child = |k: usize| u64::from(children.get(k).copied().unwrap_or(NONE));
    std::array::from_fn(|k| child(2 * k) << 32 | child(2 * k + 1))
}

/// A node as it is kept, and back: with its first word turned over, which is then never zero, as the first
/// child of a node is less than `NUMBERS` and the height of a root of four has an even number of levels.
#[inline]
fn kept_node([first, rest]: [u64; NODE]) -> [u64; NODE] {
    [!first, rest]
}

/// A pair as it is kept, and back: inverted so that it is never zero, as both children are strictly
/// below `NUMBERS`.
#[inline]
fn kept_pair([both]: [u64; 1]) -> [u64; 1] {
    [!both]
}

/// The levels of a tree from the leaves up to the root's children: where each starts among the
/// tree's numbers, how many it has, and how many of them make a node. Using pairs for width <= 4
/// keeps every tree with >= 2 leaves on an 8-byte root and shares 8-byte internal pairs on 4-leaf rows.
#[inline]
fn levels(leaves: usize) -> impl Iterator<Item = (usize, usize, usize)> {
    let (mut below, mut width) = (0, leaves);
    std::iter::from_fn(move || {
        let wide = if width <= 4 { 2 } else { WIDE };
        let level = (below, width, wide);
        below += width;
        width /= wide;
        (level.1 > 1).then_some(level)
    })
}

/// How many leaves and nodes a tree has.
fn size(leaves: usize) -> usize {
    1 + levels(leaves).map(|(_, width, _)| width).sum::<usize>()
}

/// What one leaf adds to a state's fingerprints. The fingerprints of a state are the sums over its
/// leaves, so a step's are its state's with the changed leaves taken out and put in again. A leaf of
/// zeros adds nothing, so they do not depend on how wide the tree is.
#[inline]
pub(super) fn leaf_prints(at: usize, block: &[u64]) -> (u64, u64) {
    prints_of(at, block, hash_block(block))
}

/// What a leaf whose `hash_block` is `h` adds.
#[inline]
fn prints_of(at: usize, block: &[u64], h: u64) -> (u64, u64) {
    if block.iter().fold(0, |any, word| any | word) == 0 {
        return (0, 0);
    }
    (mix(h ^ (at as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)), mix(h.rotate_left(17) ^ (at as u64 + 1).wrapping_mul(0xc2b2_ae3d_27d4_eb4f)))
}

/// The fingerprints of a row.
pub(super) fn prints(row: &[u64]) -> (u64, u64) {
    let mut all = Vec::with_capacity(row.len() + LEAF);
    all.push(row.len() as u64);
    all.extend_from_slice(row);
    all.resize(all.len().div_ceil(LEAF) * LEAF, 0);
    all.chunks(LEAF).enumerate().fold((0, 0), |(a, b), (at, block)| {
        let (x, y) = leaf_prints(at, block);
        (a.wrapping_add(x), b.wrapping_add(y))
    })
}

/// A state's tree, as the number of each leaf and node from the leaves up to the root, which is last,
/// and its row with its length before it and zeros after it.
#[derive(Default)]
pub(crate) struct Read {
    padded: Vec<u64>,
    /// The same words as the leaves have them, if the tree has an order of its own.
    ordered: Vec<u64>,
    numbers: Vec<u32>,
}

impl Read {
    pub fn words(&self) -> &[u64] {
        &self.padded[1..1 + self.padded[0] as usize]
    }

    fn leaves(&self) -> &[u64] {
        if self.ordered.is_empty() { &self.padded } else { &self.ordered }
    }

    /// The fingerprints of the row, as `prints` gives them, whatever the tree's order.
    pub fn prints(&self) -> (u64, u64) {
        self.padded.chunks(LEAF).enumerate().fold((0, 0), |(a, b), (at, block)| {
            let (x, y) = leaf_prints(at, block);
            (a.wrapping_add(x), b.wrapping_add(y))
        })
    }
}

/// The states of the roots that are blocks, and of those that are pairs: one word for each number that
/// a root may have, zero or the state plus one.
#[derive(Clone, Default)]
struct Names([Vec<Arc<[AtomicU32]>>; 2]);

impl Names {
    #[inline]
    fn get(&self, root: u32) -> Option<&AtomicU32> {
        let number = (root & !(TALL | PAIR)) as usize;
        self.0[usize::from(root & TALL != 0)].get(number / NAMED).map(|names| &names[number % NAMED])
    }

    #[inline]
    fn find(&self, root: u32) -> Option<u32> {
        self.get(root)?.load(Ordering::Relaxed).checked_sub(1)
    }
}

/// The state of each root. Only the search names states, and it reads its own names here without a lock.
#[derive(Default)]
pub(super) struct Index {
    names: Names,
}

impl Index {
    /// The state that `add` gave the root. A root past what the tree had then has none.
    #[inline]
    pub fn find(&self, root: u32) -> Option<usize> {
        self.names.find(root).map(|id| id as usize)
    }

    /// Names `id` as the state whose root is `root`, if it is a number that can be kept.
    pub fn add(&mut self, root: u32, id: usize, tree: &Shared) -> bool {
        let Some(id) = u32::try_from(id).ok().filter(|&id| id != NONE) else { return false };
        if self.names.get(root).is_none() {
            self.names.clone_from(&tree.read().names);
        }
        // A tree that ran out of room as it grew may have numbers without names.
        let Some(name) = self.names.get(root) else { return false };
        name.store(id + 1, Ordering::Relaxed);
        true
    }
}

/// What a thread needs of its own to add to the tree: numbers that it has taken, and room to work in.
#[derive(Default)]
pub(super) struct Room {
    blocks: Range<u32>,
    nodes: Range<u32>,
    pairs: Range<u32>,
    numbers: Vec<u32>,
    ordered: Vec<u64>,
    recent: Recent,
    /// The tree that the numbers are of.
    age: u32,
}

/// The pairs that a thread looked up last, with their numbers. The steps of a few states have most of their
/// pairs in common, and the table is a search through memory that no cache of the processor holds.
#[derive(Default)]
struct Recent(Vec<(u64, u32)>);

/// How many pairs a thread keeps: a power of two.
const RECENT: usize = 1 << 12;

impl Recent {
    /// The number of a pair, which `add` gives if it is not one of the last. A number stays that of its pair for as
    /// long as there is the tree, and a thread's room is of one tree.
    #[inline]
    fn or_add(&mut self, pair: u64, add: impl FnOnce() -> Result<u32, Short>) -> Result<u32, Short> {
        if self.0.is_empty() {
            // No pair is all ones, as each child is less than `NUMBERS`.
            self.0.resize(RECENT, (u64::MAX, NONE));
        }
        let at = (pair.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - RECENT.ilog2())) as usize;
        let kept = &mut self.0[at];
        if kept.0 != pair {
            *kept = (pair, add()?);
        }
        Ok(kept.1)
    }
}

/// The tree that threads read and add to.
pub(super) struct Shared {
    tree: RwLock<Tree>,
    /// Whether the tree could not grow. It does not try again.
    full: AtomicBool,
    /// Whether nothing is added any more.
    over: AtomicBool,
    /// How many trees the search had before this one.
    age: u32,
}

impl Shared {
    pub fn new(tree: Tree) -> Self {
        Shared { tree: RwLock::new(tree), full: AtomicBool::new(false), over: AtomicBool::new(false), age: 0 }
    }

    pub fn read(&self) -> RwLockReadGuard<'_, Tree> {
        self.tree.read().unwrap_or_else(|e| e.into_inner())
    }

    /// Forgets all that only finds or names a tree, once the search is over. The rows are still read back.
    pub fn finish(&self) {
        self.over.store(true, Ordering::Relaxed);
        let mut tree = self.tree.write().unwrap_or_else(|e| e.into_inner());
        (tree.block_table, tree.node_table, tree.pair_table, tree.names) = (Table::new(), Slim::new(), Slim::new(), Names::default());
    }

    /// The tree for a thread that reads and adds for a while. It may not call `read` at the same time.
    pub fn reading<'a>(&'a self, room: &'a mut Room) -> Reading<'a> {
        if room.age != self.age {
            *room = Room { age: self.age, ..Room::default() };
        }
        Reading { tree: Some(self.read()), shared: self, room }
    }

    /// Adds a row, and gives its root. None if there is no room.
    pub fn add(&self, row: &[u64]) -> Option<u32> {
        Some(self.reading(&mut Room::default()).add(row, None)?.root)
    }

    /// An order of the words, or of the bytes of a short row, in which the rows of these roots would share more nodes, if there is one that
    /// is worth a new tree.
    pub fn better_order(&self, roots: &[u32]) -> Option<Order> {
        let (mut rows, mut leaves, mut internal_nodes, mut internal_pairs) =
            (Vec::with_capacity(roots.len()), HashSet::new(), HashSet::new(), HashSet::new());
        let mut tops = 0.0;
        for some in roots.chunks(1024) {
            // A few rows at a time, as the tree does not grow while it is read.
            let tree = self.read();
            for &root in some {
                let Read { padded, numbers, .. } = tree.read(root)?;
                let (of_leaves, above) = numbers.split_at(padded.len() / LEAF);
                leaves.extend(of_leaves.iter().copied());
                let mut at_n = 0;
                for (_, level_w, wide) in levels(padded.len() / LEAF) {
                    let next_w = level_w / wide;
                    if next_w == 1 {
                        tops += PAIR_BYTES;
                    } else {
                        let slice = &above[at_n..at_n + next_w];
                        if wide == 2 {
                            internal_pairs.extend(slice.iter().copied());
                        } else {
                            internal_nodes.extend(slice.iter().copied());
                        }
                        at_n += next_w;
                    }
                }
                rows.push(padded);
            }
        }
        // Rows that need fewer leaves than others have no nodes below their root now.
        let before = leaves.len() as f64 * LEAF_BYTES
            + internal_nodes.len() as f64 * NODE_BYTES
            + internal_pairs.len() as f64 * PAIR_BYTES
            + tops;
        let width = rows.iter().map(Vec::len).max()?;
        if width <= FEW {
            let mut sample = Sample::new(FEW * 8);
            for mut row in rows {
                row.resize(FEW, 0);
                sample.add(row.into_iter().flat_map(u64::to_le_bytes).map(u64::from));
            }
            let order = sample.order(&[(LEAF * 8, LEAF_BYTES)], before - roots.len() as f64 * PAIR_BYTES)?;
            return Some(Order::Bytes(Box::new(std::array::from_fn(|place| order[place] as u8))));
        }
        let mut groups: Vec<(usize, f64)> = levels(width / LEAF)
            .filter(|&(_, level_w, wide)| level_w / wide > 1)
            .map(|(_, level_w, wide)| (width / (level_w / wide), if wide == 2 { PAIR_BYTES } else { NODE_BYTES }))
            .collect();
        groups.reverse();
        if groups.is_empty() {
            return None;
        }
        groups.push((LEAF, LEAF_BYTES));
        let mut sample = Sample::new(width);
        for mut row in rows {
            row.resize(width, 0);
            sample.add(row);
        }
        sample.order(&groups, before - roots.len() as f64 * PAIR_BYTES).map(Order::Words)
    }

    /// A tree with the same rows, each in this order, and the root of each of `roots` in
    /// it. None if there is no room.
    pub fn reordered(&self, order: Order, roots: &[u32], threads: usize) -> Option<(Self, Vec<u32>)> {
        let old = self.read();
        self.copy_into(&old, Tree::ordered(order, old.may_take), roots, threads)
    }

    /// A tree with the same rows in the same order, grown fresh: what raced adds and growing tables
    /// left spare is free again, so it has room where the old tree had none. The old tree's budget
    /// goes to the new one before it is built, so that it fits where the old tree could not grow;
    /// the caller drops the old tree without giving it back. None if there is no room even so: the
    /// old tree keeps its budget then.
    pub fn rebuilt(&self, roots: &[u32], threads: usize) -> Option<(Self, Vec<u32>)> {
        let old = self.read();
        let gave = memory::tree_budgeted().then(|| {
            let bytes = (old.bytes() + old.name_bytes()) as u64;
            memory::tree_gave_back(bytes);
            bytes
        });
        let same = Tree { least: old.least, order: old.order.clone(), ..Tree::new(0, old.may_take) };
        let built = self.copy_into(&old, same, roots, threads);
        if built.is_none() {
            if let Some(bytes) = gave {
                memory::tree_took(bytes);
            }
        }
        built
    }

    /// Whether the tree could not grow. It adds no more until it is replaced.
    pub fn is_full(&self) -> bool {
        self.full.load(Ordering::Relaxed)
    }

    /// How many trees the search had before this one, which marks the room a thread works with.
    pub fn age(&self) -> u32 {
        self.age
    }

    /// A tree `into`, with the same rows as `old`, and the root of each of `roots` in it. None if
    /// there is no room.
    fn copy_into(&self, old: &Tree, into: Tree, roots: &[u32], threads: usize) -> Option<(Self, Vec<u32>)> {
        let new = Shared { age: self.age + 1, ..Shared::new(into) };
        let copied = |roots: &[u32]| {
            let mut room = Room::default();
            let mut all = Vec::with_capacity(roots.len());
            for some in roots.chunks(1024) {
                let mut tree = new.reading(&mut room);
                for &root in some {
                    all.push(tree.add(old.read(root)?.words(), None)?.root);
                }
            }
            Some(all)
        };
        let parts: Vec<_> = std::thread::scope(|scope| {
            let all: Vec<_> = roots.chunks(roots.len().div_ceil(threads).max(1)).map(|part| scope.spawn(|| copied(part))).collect();
            all.into_iter().map(|one| one.join().ok().flatten()).collect()
        });
        let Some(parts) = parts.into_iter().collect::<Option<Vec<_>>>() else {
            new.read().give_back();
            return None;
        };
        Some((new, parts.concat()))
    }

    fn grow(&self) -> bool {
        let grown = !self.full.load(Ordering::Relaxed) && self.tree.write().unwrap_or_else(|e| e.into_inner()).grow();
        if !grown {
            self.full.store(true, Ordering::Relaxed);
        }
        grown
    }
}

/// See [`Shared::reading`].
pub(super) struct Reading<'a> {
    shared: &'a Shared,
    tree: Option<RwLockReadGuard<'a, Tree>>,
    room: &'a mut Room,
}

/// A row that the tree has: its root, and its state if the search has named one.
pub(super) struct Added {
    pub root: u32,
    pub known: Option<u32>,
}

impl Reading<'_> {
    pub fn tree(&self) -> &Tree {
        self.tree.as_ref().expect("the tree is read again once it has grown")
    }

    /// Adds a row. With `from`, the tree of the state the step left, only the blocks that changed are looked up, and the nodes above them. None if there is no room, or if the row is wider
    /// than any tree may be.
    #[inline]
    pub fn add(&mut self, row: &[u64], from: Option<&Read>) -> Option<Added> {
        loop {
            let tree = self.tree.as_ref().expect("the tree is read again once it has grown");
            if row.len() >= MOST_LEAVES * LEAF || self.shared.over.load(Ordering::Relaxed) {
                return None;
            }
            if let Ok(root) = tree.add(row, from, self.room) {
                return Some(Added { root, known: tree.names.find(root) });
            }
            // The tree grows only once no thread reads it, this one too.
            self.tree = None;
            let grown = self.shared.grow();
            self.tree = Some(self.shared.read());
            grown.then_some(())?;
        }
    }
}

pub(super) struct Tree {
    /// The fewest leaves a tree has: a power of two.
    least: usize,
    blocks: Chunks,
    block_table: Table,
    nodes: Chunks,
    node_table: Slim,
    pairs: Chunks,
    pair_table: Slim,
    names: Names,
    order: Order,
    may_take: fn(u64) -> bool,
}

impl Tree {
    /// A tree for rows of about `width` words. A shorter one has as many leaves, so that it shares nodes
    /// with the others, and a longer one more. Rows that fit one leaf need no node.
    pub fn new(width: usize, may_take: fn(u64) -> bool) -> Self {
        let least = (width + 1).div_ceil(LEAF).next_power_of_two();
        Tree { least, blocks: Chunks::new(), block_table: Table::new(), nodes: Chunks::new(), node_table: Slim::new(), pairs: Chunks::new(), pair_table: Slim::new(), names: Names::default(), order: Order::AsItIs, may_take }
    }

    fn ordered(order: Order, may_take: fn(u64) -> bool) -> Self {
        Tree { least: order.len() / LEAF, order, ..Tree::new(0, may_take) }
    }

    /// The memory that the names of the roots take.
    pub fn name_bytes(&self) -> usize {
        self.names.0.iter().map(Vec::len).sum::<usize>() * NAMED * 4
    }

    /// The memory that the leaves, the nodes and their tables take.
    pub fn bytes(&self) -> usize {
        self.blocks.bytes() + self.block_table.bytes() + self.nodes.bytes() + self.node_table.bytes() + self.pairs.bytes() + self.pair_table.bytes()
    }

    /// Says that this tree goes, for the budget of the next.
    pub fn give_back(&self) {
        memory::tree_gave_back((self.bytes() + self.name_bytes()) as u64);
    }

    /// How many leaves the tree of a row of `width` words has: one word says how many follow.
    #[inline]
    fn leaves(&self, width: usize) -> usize {
        (width + 1).div_ceil(LEAF).next_power_of_two().max(self.least)
    }

    #[inline]
    fn block(&self, number: u32) -> [u64; LEAF] {
        self.blocks.get(number as usize * LEAF).expect("a kept block")
    }

    #[inline]
    fn node(&self, number: u32) -> Option<[u64; NODE]> {
        self.nodes.get(number as usize * NODE).map(kept_node)
    }

    #[inline]
    fn pair(&self, number: u32) -> Option<u64> {
        self.pairs.get(number as usize).map(kept_pair).map(|[both]| both)
    }

    #[inline]
    fn add_block(&self, block: &[u64; LEAF], hash: u64, room: &mut Range<u32>) -> Result<u32, Short> {
        let next = || {
            let number = next_of(room, &self.blocks, LEAF)?;
            self.blocks.set(number as usize * LEAF, block);
            Some(number)
        };
        let (number, new) = self.block_table.find_or_add(hash, |n| same_leaf(&self.block(n), block), next)?;
        room.start += u32::from(new);
        Ok(number)
    }

    #[inline]
    fn add_node(&self, node: [u64; NODE], room: &mut Range<u32>) -> Result<u32, Short> {
        Self::add_small(&self.nodes, &self.node_table, kept_node(node), hash_block(&node), room)
    }

    #[inline]
    fn add_pair(&self, pair: [u64; 1], room: &mut Range<u32>) -> Result<u32, Short> {
        Self::add_small(&self.pairs, &self.pair_table, kept_pair(pair), hash_block(&pair), room)
    }

    /// Adds words of which the first is not zero, as the table grows from all those that are not.
    #[inline]
    fn add_small<const N: usize>(chunks: &Chunks, table: &Slim, words: [u64; N], hash: u64, room: &mut Range<u32>) -> Result<u32, Short> {
        let mut set = None;
        let next = || {
            let number = next_of(room, chunks, N).filter(|&number| table.holds(number))?;
            chunks.set(number as usize * N, &words);
            set = Some(number);
            set
        };
        let (number, new) = table.find_or_add(hash, |n| chunks.get(n as usize * N) == Some(words), next)?;
        if new {
            room.start += 1;
        } else if let Some(unused) = set {
            // Another thread added the same first. These words must not look like a second one.
            chunks.set(unused as usize * N, &[0; N]);
        }
        Ok(number)
    }

    /// Makes room for one more of each, if there may be: every number is less than `NUMBERS`, as a
    /// chunk of numbers is only added if all of them are.
    fn grow(&mut self) -> bool {
        let numbered = |chunks: &Chunks, each: usize| !chunks.is_full() || (chunks.len() + CHUNK) / each <= NUMBERS as usize;
        numbered(&self.blocks, LEAF) && numbered(&self.nodes, NODE) && numbered(&self.pairs, 1)
            && self.blocks.grow(self.may_take) && self.nodes.grow(self.may_take) && self.pairs.grow(self.may_take)
            && self.block_table.grow(self.may_take)
            && Self::grow_small(&self.nodes, &mut self.node_table, self.may_take, |kept| hash_block(&kept_node(kept)))
            && Self::grow_small(&self.pairs, &mut self.pair_table, self.may_take, |kept: [u64; 1]| hash_block(&kept_pair(kept)))
            && self.name()
    }

    fn grow_small<const N: usize>(chunks: &Chunks, table: &mut Slim, may_take: fn(u64) -> bool, hash: impl Fn([u64; N]) -> u64 + Sync) -> bool {
        let most = chunks.chunks.len() * CHUNK / N;
        table.grow(may_take, most, chunks.len() / N, |number| chunks.get(number as usize * N).filter(|words| words[0] != 0).map(&hash))
    }

    /// Makes room for the name of every number that a root may have.
    fn name(&mut self) -> bool {
        let blocks = if self.least == 1 { self.blocks.chunks.len() * CHUNK / LEAF } else { 0 };
        let pairs = self.pairs.chunks.len() * CHUNK;
        for (names, numbers) in self.names.0.iter_mut().zip([blocks, pairs]) {
            while names.len() * NAMED < numbers {
                if !(self.may_take)(NAMED as u64 * 4) {
                    return false;
                }
                names.push((0..NAMED).map(|_| AtomicU32::new(0)).collect());
            }
        }
        true
    }

    /// See [`Reading::add`]. The row fits.
    fn add(&self, row: &[u64], old: Option<&Read>, room: &mut Room) -> Result<u32, Short> {
        let Room { blocks, nodes, pairs, numbers, ordered, recent, .. } = room;
        numbers.clear();
        // The padded row is the length, the row and zeros: a leaf past the first lies in the row
        // itself, up to the one that ends it.
        let mut edge = [0u64; LEAF];
        let leaves = self.leaves(row.len());
        if !self.order.is_as_it_is() {
            let word = |at: usize| if at == 0 { row.len() as u64 } else { row.get(at - 1).copied().unwrap_or(0) };
            self.order.put(word, leaves * LEAF, ordered);
        }
        let before = old.map(Read::leaves);
        for at in 0..leaves {
            let (first, last) = ((at * LEAF).max(1) - 1, ((at + 1) * LEAF - 1).min(row.len()));
            let block: &[u64; LEAF] = if !self.order.is_as_it_is() {
                ordered[at * LEAF..][..LEAF].try_into().expect("a leaf")
            } else if at > 0 && last == first + LEAF {
                row[first..last].try_into().expect("a leaf")
            } else {
                edge.fill(0);
                let skip = usize::from(at == 0);
                if at == 0 {
                    edge[0] = row.len() as u64;
                }
                if first < last {
                    edge[skip..skip + last - first].copy_from_slice(&row[first..last]);
                }
                &edge
            };
            let same = old.zip(before).filter(|(_, before)| before.get(at * LEAF..(at + 1) * LEAF).is_some_and(|words| same_leaf(words, block)));
            numbers.push(match same {
                Some((old, _)) => old.numbers[at],
                None => self.add_block(block, hash_block(block), blocks)?,
            });
        }
        let old = old.filter(|old| old.padded.len() == leaves * LEAF);
        for (below, width, wide) in levels(leaves) {
            for j in 0..width / wide {
                let at = below + wide * j;
                let children = &numbers[at..at + wide];
                let number = match old.filter(|old| old.numbers[at..at + wide] == *children) {
                    Some(old) => old.numbers[below + width + j],
                    None if width == wide => {
                        let [first, _] = node_of(children);
                        let pair = first | height(leaves);
                        recent.or_add(pair, || self.add_pair([pair], pairs))? | TALL | PAIR
                    }
                    None if wide == 2 => {
                        let [first, _] = node_of(children);
                        recent.or_add(first, || self.add_pair([first], pairs))?
                    }
                    None => self.add_node(node_of(children), nodes)?,
                };
                numbers.push(number);
            }
        }
        Ok(*numbers.last().expect("a tree has a root"))
    }

    /// The row whose root this is, with its tree.
    pub fn read(&self, root: u32) -> Option<Read> {
        let mut read = Read::default();
        self.read_over(root, &mut read)?;
        Some(read)
    }

    /// As `read`, over what `read` holds, which is of no use if there is no such row.
    pub fn read_over(&self, root: u32, read: &mut Read) -> Option<()> {
        let Read { padded, ordered, numbers } = read;
        let mut leaves = 1;
        if root & TALL != 0 {
            let first = self.pair(root & !(TALL | PAIR))?;
            leaves <<= first >> 62 | (first >> 30 & 3) << 2;
        }
        numbers.clear();
        numbers.resize(size(leaves), NONE);
        let mut plan = [(0usize, 0usize, 0usize); 16];
        let mut depth = 0usize;
        for level in levels(leaves) {
            plan[depth] = level;
            depth += 1;
        }
        let last = numbers.len() - 1;
        numbers[last] = root;
        for &(below, width_below, wide) in plan[..depth].iter().rev() {
            let width = width_below / wide;
            let top = below + width_below;
            for j in 0..width {
                if width == 1 {
                    let first = self.pair(root & !(TALL | PAIR))? ^ height(leaves);
                    numbers[below] = (first >> 32) as u32;
                    numbers[below + 1] = first as u32;
                } else if wide == 2 {
                    let first = self.pair(numbers[top + j])?;
                    numbers[below + 2 * j] = (first >> 32) as u32;
                    numbers[below + 2 * j + 1] = first as u32;
                } else {
                    let node = self.node(numbers[top + j])?;
                    for (k, child) in numbers[below + wide * j..][..wide].iter_mut().enumerate() {
                        *child = (node[k / 2] >> (32 * (1 - k % 2))) as u32;
                    }
                }
            }
        }
        padded.clear();
        for &number in &numbers[..leaves] {
            padded.extend(self.blocks.get::<LEAF>(number as usize * LEAF)?);
        }
        ordered.clear();
        if !self.order.is_as_it_is() {
            std::mem::swap(padded, ordered);
            self.order.back(ordered, padded);
        }
        usize::try_from(padded[0]).ok().filter(|&n| n < leaves * LEAF)?;
        Some(())
    }
}

/// The next number of those that a thread has taken for things of `each` words, or of the next few.
#[inline]
fn next_of(room: &mut Range<u32>, chunks: &Chunks, each: usize) -> Option<u32> {
    if room.start == room.end {
        *room = chunks.take(each)?;
    }
    Some(room.start)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn shared(width: usize, may_take: fn(u64) -> bool) -> Shared {
        Shared::new(Tree::new(width, may_take))
    }

    fn row(seed: u64, width: usize) -> Vec<u64> {
        (0..width as u64).map(|k| if (k * 7 + seed).is_multiple_of(11) { seed * 1000 + k } else { 0 }).collect()
    }

    fn add(tree: &Shared, row: &[u64]) -> Added {
        tree.reading(&mut Room::default()).add(row, None).unwrap()
    }

    #[test]
    fn rows_of_all_widths_share_a_tree_and_each_has_its_own_root() {
        for least in [1, 3, 4, 20, 70] {
            let tree = shared(least, |_| true);
            let rows: Vec<Vec<u64>> = (0..600).map(|k| (0..k as u64 % 150).map(|j| if j * 7 % 11 < k as u64 / 150 { j % 3 } else { 0 }).collect()).collect();
            let mut index = Index::default();
            let mut names: Vec<(Vec<u64>, u32)> = Vec::new();
            for r in &rows {
                let scratch = add(&tree, r);
                assert_eq!(tree.read().read(scratch.root).unwrap().words(), r);
                // From a state of any width, narrower or wider.
                for (before, root) in names.iter().rev().step_by(37).take(6) {
                    let read = tree.read().read(*root).unwrap();
                    assert_eq!((read.words(), read.prints()), (&before[..], prints(before)));
                    let step = tree.reading(&mut Room::default()).add(r, Some(&read)).unwrap();
                    assert_eq!((step.root, step.known), (scratch.root, scratch.known));
                }
                let had = names.iter().position(|(kept, _)| kept == r);
                assert_eq!((had, had), (scratch.known.map(|id| id as usize), index.find(scratch.root)));
                if had.is_none() {
                    assert!(index.add(scratch.root, names.len(), &tree));
                    names.push((r.clone(), scratch.root));
                }
            }
            let mut roots: Vec<u32> = names.iter().map(|(_, root)| *root).collect();
            roots.sort();
            roots.dedup();
            assert_eq!(roots.len(), names.len());
        }
    }

    #[test]
    fn a_root_is_no_node_below_another_and_a_row_too_wide_has_none() {
        // The leaves of the one are numbered as the nodes of the other are.
        let tree = shared(1, |_| true);
        let rows: Vec<Vec<u64>> = (1..200).map(|n| vec![0; n]).chain((1..200).map(|n| vec![n as u64; 15])).collect();
        let roots: Vec<u32> = rows.iter().map(|r| add(&tree, r).root).collect();
        for (r, root) in rows.iter().zip(roots) {
            assert_eq!(tree.read().read(root).unwrap().words(), r);
        }
        let widest = vec![1; MOST_LEAVES * LEAF - 1];
        assert_eq!(tree.read().read(add(&tree, &widest).root).unwrap().words(), widest);
        assert!(tree.add(&vec![1; MOST_LEAVES * LEAF]).is_none());
    }

    #[test]
    fn equal_rows_have_equal_roots_and_read_back() {
        let tree = shared(100, |_| true);
        let mut index = Index::default();
        let rows: Vec<_> = (0..50).map(|seed| row(seed, 100 - (seed as usize % 3))).collect();
        let mut roots = Vec::new();
        for (id, r) in rows.iter().enumerate() {
            let Added { root, known } = add(&tree, r);
            assert_eq!((known, index.find(root)), (None, None));
            assert_eq!(tree.read().read(root).unwrap().words(), r);
            assert!(index.add(root, id, &tree));
            roots.push(root);
        }
        for (id, r) in rows.iter().enumerate() {
            let Added { root, known, .. } = add(&tree, r);
            assert_eq!((root, known, index.find(root)), (roots[id], Some(id as u32), Some(id)));
        }
        roots.sort();
        roots.dedup();
        assert_eq!(roots.len(), rows.len());
    }

    #[test]
    fn a_step_from_a_kept_state_has_the_root_of_the_same_row_from_scratch() {
        let tree = shared(200, |_| true);
        let first = row(3, 200);
        let Added { root, .. } = add(&tree, &first);
        let read = tree.read().read(root).unwrap();
        let mut next = first.clone();
        next[17] = 99;
        next[150] = 0;
        next.push(5);
        let step = tree.reading(&mut Room::default()).add(&next, Some(&read)).unwrap();
        let whole = add(&tree, &next);
        assert_eq!(step.root, whole.root);
        assert_eq!(tree.read().read(step.root).unwrap().words(), next);
        let mut wide = first.clone();
        wide.extend([7; 40]);
        assert_eq!(tree.read().read(tree.add(&wide).unwrap()).unwrap().words(), wide);
    }

    #[test]
    fn a_finished_tree_reads_its_rows_and_adds_none() {
        let tree = shared(10, |_| true);
        let rows: Vec<_> = (0..500).map(|seed| row(seed, 10 + seed as usize % 9)).collect();
        let roots: Vec<u32> = rows.iter().map(|r| add(&tree, r).root).collect();
        tree.finish();
        assert!(rows.iter().zip(roots).all(|(r, root)| tree.read().read(root).unwrap().words() == r));
        assert!(tree.add(&rows[0]).is_none());
    }

    #[test]
    fn a_tree_in_a_better_order_has_the_same_rows_with_fewer_nodes() {
        let tree = shared(28, |_| true);
        // Two numbers that go their own ways, each in words of both halves. Some rows are shorter, and some
        // of the later ones wider than all that the order was made for.
        let row = |a: u64, b: u64| (0..28 + (a + b) % 3).map(|at| if at % 2 == 0 { a * at } else { b + at }).collect::<Vec<u64>>();
        let rows: Vec<_> = (0..200).flat_map(|a| (0..200).map(move |b| row(a, b))).collect();
        let roots: Vec<u32> = rows.iter().map(|r| add(&tree, r).root).collect();
        let order = tree.better_order(&roots).expect("400 nodes and not 80,000");
        let (new, again) = tree.reordered(order, &roots, 3).unwrap();
        let nodes = |tree: &Shared| tree.read().node_table.taken.iter().map(|taken| taken.0.load(Ordering::Relaxed)).sum::<usize>();
        assert!(nodes(&new) < nodes(&tree) / 10, "{} {}", nodes(&new), nodes(&tree));
        for (r, &root) in rows.iter().zip(&again) {
            let read = new.read().read(root).unwrap();
            assert_eq!((read.words(), read.prints()), (&r[..], prints(r)));
            assert_eq!(add(&new, r).root, root);
        }
        let wide: Vec<u64> = (0..90).collect();
        let read = new.read().read(again[7]).unwrap();
        for next in [&rows[8], &rows[4000], &wide, &vec![], &vec![0; 31], &vec![0; 32]] {
            let step = new.reading(&mut Room::default()).add(next, Some(&read)).unwrap();
            assert_eq!(step.root, add(&new, next).root);
            let back = new.read().read(step.root).unwrap();
            assert_eq!((back.words(), back.prints()), (&next[..], prints(next)));
            let from_wide = new.reading(&mut Room::default()).add(&rows[8], Some(&back)).unwrap();
            assert_eq!(from_wide.root, again[8]);
        }
        let mut distinct = again;
        distinct.sort_unstable();
        distinct.dedup();
        assert_eq!(distinct.len(), rows.len());
    }

    #[test]
    fn a_short_row_is_split_by_its_bytes() {
        let tree = shared(3, |_| true);
        // Two numbers that share a word, and a row that no order was made for.
        let rows: Vec<Vec<u64>> = (0..40_000u64).map(|n| vec![(n % 200) | ((n / 200) << 8), n % 200, 5]).collect();
        let roots: Vec<u32> = rows.iter().map(|r| add(&tree, r).root).collect();
        let order = tree.better_order(&roots).expect("400 leaves and not 40,000");
        let (new, again) = tree.reordered(order, &roots, 2).unwrap();
        let leaves = |tree: &Shared| tree.read().block_table.taken.iter().map(|taken| taken.0.load(Ordering::Relaxed)).sum::<usize>();
        assert!(leaves(&tree) == 40_000 && leaves(&new) <= 1_000, "{}", leaves(&new));
        for (r, &root) in rows.iter().zip(&again) {
            assert_eq!(new.read().read(root).unwrap().words(), r);
        }
        let wide: Vec<u64> = (0..50).collect();
        let back = new.read().read(add(&new, &wide).root).unwrap();
        assert_eq!((back.words(), back.prints()), (&wide[..], prints(&wide)));
        assert_eq!(new.reading(&mut Room::default()).add(&rows[9], Some(&back)).unwrap().root, again[9]);
        let distinct: HashSet<u32> = again.into_iter().collect();
        assert_eq!(distinct.len(), rows.len());
    }

    #[test]
    fn a_few_wide_rows_do_not_make_all_trees_taller() {
        let tree = shared(12, |_| true);
        // Each leaf has a number of its own, so a node above two of them would be new in most rows.
        let number = |n: u64, leaf: u64| mix(n * 4 + leaf) % 1000;
        let rows = (0..10_000u64).map(|n| (0..if n % 100 == 0 { 20 } else { 12 }).map(|at| number(n, (at + 1) / 4)).collect::<Vec<u64>>());
        let roots: Vec<u32> = rows.map(|r| add(&tree, &r).root).collect();
        assert!(tree.better_order(&roots).is_none());
    }

    #[test]
    fn a_root_from_a_tree_that_ran_out_while_it_grew_has_no_state_rather_than_a_panic() {
        static LEFT: AtomicUsize = AtomicUsize::new(0);
        let may_take = |_| {
            let left = LEFT.load(Ordering::Relaxed);
            LEFT.store(left.saturating_sub(1), Ordering::Relaxed);
            left > 0
        };
        // Rows whose trees are leaves, have two leaves, and four.
        for width in [2, 5, 12] {
            let mut unnamed = 0;
            for left in 0..40 {
                LEFT.store(left, Ordering::Relaxed);
                let (tree, mut index) = (shared(width, may_take), Index::default());
                for (id, root) in (0..3_000).filter_map(|n| tree.add(&vec![n; width])).enumerate() {
                    if index.add(root, id, &tree) {
                        assert_eq!(index.find(root), Some(id));
                    } else {
                        unnamed += 1;
                    }
                }
            }
            assert!(unnamed > 0, "no budget ran out between the numbers and their names");
        }
    }

    #[test]
    fn tables_that_grow_while_threads_add_the_same_rows_number_each_once() {
        // Two leaves under a pair, eight under two nodes and a pair, and four under one node.
        for width in [6, 30, 14] {
            let tree = shared(width, |_| true);
            let row = |n: u64| (0..width as u64).map(|at| if at < 3 { n % 600 } else if at + 3 >= width as u64 { n / 600 } else { 0 }).collect::<Vec<u64>>();
            let roots: Vec<Vec<u32>> = std::thread::scope(|scope| {
                let add_all = |turn: u64| {
                    let (mut room, row, tree) = (Room::default(), &row, &tree);
                    move || {
                        // Half of the threads go the other way, so they meet, and all run into the same tables.
                        let order = |n: u64| if turn.is_multiple_of(2) { n } else { 299_999 - n };
                        let mut roots = vec![0; 300_000];
                        for n in 0..300_000 {
                            roots[order(n) as usize] = tree.reading(&mut room).add(&row(order(n)), None).unwrap().root;
                        }
                        roots
                    }
                };
                let threads: Vec<_> = (0..4).map(|turn| scope.spawn(add_all(turn))).collect();
                threads.into_iter().map(|thread| thread.join().unwrap()).collect()
            });
            assert!(roots.iter().all(|of_one| *of_one == roots[0]), "{width}");
            let distinct: HashSet<u32> = roots[0].iter().copied().collect();
            assert_eq!(distinct.len(), 300_000);
            let tree = tree.read();
            let top = &tree.pair_table;
            let taken: usize = top.taken.iter().map(|taken| taken.0.load(Ordering::Relaxed)).sum();
            let slots = top.shards.iter().flatten().filter(|slot| slot.load(Ordering::Relaxed) != 0).count();
            let expected = if width == 14 { 301_100 } else { 300_000 };
            assert_eq!((taken, slots), (expected, expected), "{width}");
            assert!((0..300_000).step_by(997).all(|n| tree.read(roots[0][n]).unwrap().words() == row(n as u64)));
        }
    }

    #[test]
    fn numbers_get_more_bits_even_when_there_is_no_room_for_more_slots() {
        let mut table = Slim::new();
        let hash = |number: u32| mix(u64::from(number) + 1);
        let most = 1 << table.bits;
        let add = |table: &Slim, number: u32| table.find_or_add(hash(number), |n| n == number, || Some(number)).unwrap();
        (0..1_000).for_each(|number| assert_eq!(add(&table, number), (number, true)));
        assert!(table.holds(most - 2) && !table.holds(most - 1));
        assert!(table.grow(|_| false, most as usize, 1_000, |number| Some(hash(number))));
        assert!(table.holds(most - 1));
        assert_eq!(add(&table, most - 1), (most - 1, true));
        assert_eq!(add(&table, most - 1), (most - 1, false));
        (0..1_000).for_each(|number| assert_eq!(add(&table, number), (number, false)));
    }

    #[test]
    fn no_room_means_no_root() {
        let tree = shared(10, |_| false);
        assert_eq!(tree.add(&[1, 2, 3]), None);
    }

    #[test]
    fn threads_that_add_the_same_rows_at_once_get_the_same_roots() {
        let tree = shared(20, |_| true);
        let rows: Vec<_> = (0..30_000u64).map(|k| (0..20).map(|j| k * j % 97 + (k >> j)).collect::<Vec<u64>>()).collect();
        let roots: Vec<Vec<u32>> = std::thread::scope(|scope| {
            let add_all = || {
                let mut room = Room::default();
                rows.chunks(50).flat_map(|some| {
                    let mut tree = tree.reading(&mut room);
                    some.iter().map(|r| tree.add(r, None).unwrap().root).collect::<Vec<_>>()
                }).collect()
            };
            let threads: Vec<_> = (0..4).map(|_| scope.spawn(add_all)).collect();
            threads.into_iter().map(|thread| thread.join().unwrap()).collect()
        });
        assert!(roots.iter().all(|of_one| *of_one == roots[0]));
        for (r, &root) in rows.iter().zip(&roots[0]) {
            assert_eq!(tree.read().read(root).unwrap().words(), r);
        }
        let (mut distinct, mut found) = (rows.clone(), roots[0].clone());
        distinct.sort();
        distinct.dedup();
        found.sort();
        found.dedup();
        assert_eq!(distinct.len(), found.len());
    }

    #[test]
    fn a_tree_that_could_not_grow_is_rebuilt_with_room_and_the_same_rows() {
        static SHUT: AtomicBool = AtomicBool::new(false);
        fn may_take(_: u64) -> bool {
            !SHUT.load(Ordering::Relaxed)
        }
        let tree = shared(3, may_take);
        let row = |n: u64| vec![n % 1_000, n / 1_000, n % 7];
        let mut roots: Vec<u32> = (0..100_000u64).map(|n| add(&tree, &row(n)).root).collect();
        // With nothing more to take, the next growth fails, and the tree says it is full.
        SHUT.store(true, Ordering::Relaxed);
        let mut room = Room::default();
        let mut more = 100_000u64;
        let filled = loop {
            if more >= 400_000 {
                break false;
            }
            match tree.reading(&mut room).add(&row(more), None) {
                Some(added) => roots.push(added.root),
                None => break true,
            }
            more += 1;
        };
        assert!(filled, "a tree that may not take never runs out");
        assert!(tree.is_full());
        // A fresh tree of the same rows in the same order has room again, once taking is allowed.
        SHUT.store(false, Ordering::Relaxed);
        let (new, again) = tree.rebuilt(&roots, 3).expect("room for the same rows, grown fresh");
        assert!(!new.is_full());
        assert_eq!(new.age(), tree.age() + 1);
        for (n, &root) in (0..more).zip(&again) {
            assert_eq!(new.read().read(root).unwrap().words(), row(n));
            assert_eq!(add(&new, &row(n)).root, root);
        }
        let extra: Vec<u32> = (0..50_000u64).map(|n| add(&new, &row(more + n)).root).collect();
        for (n, &root) in (0..50_000u64).zip(&extra) {
            assert_eq!(new.read().read(root).unwrap().words(), row(more + n));
        }
        let distinct: HashSet<u32> = again.iter().chain(&extra).copied().collect();
        assert_eq!(distinct.len(), again.len() + extra.len());
    }
}
