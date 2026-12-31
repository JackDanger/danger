//! Every state kept, as a tree of shared blocks (the collapse compression of SPIN and LTSmin).
//!
//! A row of words is cut into blocks of [`LEAF`] words, and the blocks are the leaves of a tree. Each
//! distinct block is kept once (with `ZERO_BLOCK` reserved for the all-zero leaf), and so is each
//! distinct internal node or pair. A tree has a power of two of leaves, so its root is always either
//! a single block or a pair of children. Two states are the same exactly when their root pair (left,
//! right, height) is the same. A step changes few blocks, so a new state shares most of its subtree
//! with all the others.
//!
//! Workers add leaves and internal nodes concurrently ([`Reading::add`]) and look up root pairs in
//! `root_table` without locking. Only the single search thread assigns sequential state IDs and
//! admits new root pairs ([`Shared::admit_root`]), storing them directly in bit-packed [`Roots`]
//! chunks indexed by state ID — eliminating the separate `names` table and root-ID list.
//!
//! The nodes below the root are shared only as far as the words below them take the same values
//! together. So once a search has many states, it learns from the first of them which words change
//! together ([`Shared::better_order`]), and goes on with a tree whose leaves have the words in that
//! order.

use super::bits::Near;
use super::history::{self, SpillBudget};
use super::memory;
use super::order::{Order, Sample, FEW, LEAF_BYTES, NODE_BYTES, PAIR_BYTES};
use std::collections::HashSet;
use std::fs::File;
use std::io::{Seek, SeekFrom, Write};
use std::ops::Range;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, RwLock, RwLockReadGuard};

/// The words of a leaf.
pub(super) const LEAF: usize = 4;

/// The children of a node, except of a root that has two or an internal pair of a 4-leaf tree.
const WIDE: usize = 4;

/// The numbers of a node's children, two to a word.
const NODE: usize = WIDE / 2;

/// No child.
const NONE: u32 = u32::MAX;

/// Reserved block number for the all-zero leaf `[0u64; LEAF]`.
const ZERO_BLOCK: u32 = 0;

/// Every number of a block, node, or internal pair is strictly less than this. A root's height goes
/// in the two bits above each child (bits 62..63 and 30..31), which no child uses. Keeping bits
/// 0..30 strictly below all-ones ensures `!pair` is never zero and `pair` is never `u64::MAX`.
const NUMBERS: u32 = (1 << 30) - 1;

/// Mask of a child number inside a half-word of a pair.
const CHILD_MASK: u32 = (1 << 30) - 1;

/// The most leaves a tree has, as the height field holds 4 bits (`0..=15`).
const MOST_LEAVES: usize = 1 << 15;

/// How many words a chunk of [`Chunks`] holds: 128 KiB, a whole number of leaves.
const CHUNK: usize = 1 << 14;

/// How many numbers a thread takes at a time for the blocks or the nodes that it adds: a chunk holds a
/// whole number of times as many.
const TAKE: usize = 64;

/// How many admitted root pairs a sealed chunk of [`Roots`] holds.
const ROOT_CHUNK: usize = 1 << 13;

/// How many chunks of roots are sealed at once at most. Each time, all threads wait for the last to end its share.
const MOST_AT_ONCE: usize = 32;

/// How many parts a table is cut into, by the low bits of the hash. Each part grows on its own, so
/// a table never asks for twice its size at once.
const SHARDS: usize = 64;

/// How many nodes go into a larger table at a time.
const BATCH: usize = 64;

/// How many pairs a thread keeps in its direct-mapped cache: a power of two.
const RECENT: usize = 1 << 12;
const RECENT_BLOCKS: usize = 1 << 10;
const RECENT_NODES: usize = 1 << 11;

/// Which chunk store and table ran short of room.
#[derive(Clone, Copy, Debug)]
enum Need {
    Block,
    Node,
    Pair,
}

/// The root of a row returned by [`Reading::add`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Root {
    /// Already admitted under this sequential state ID.
    Known(u32),
    /// Encoded `(left, right, height)` root pair not yet admitted when looked up.
    /// A 1-leaf row uses `height == 0` with `left = block_id` and `right = 0`.
    Pair(u64),
}

/// Anonymous unlinked file holding spilled immutable tree chunks under the shared disk budget.
struct TreeSpill {
    budget: Arc<SpillBudget>,
    file: Option<File>,
    #[cfg(not(unix))]
    lock: std::sync::Mutex<()>,
    len: u64,
    error: Option<String>,
}

impl TreeSpill {
    fn new(budget: Arc<SpillBudget>) -> Self {
        TreeSpill {
            budget,
            file: None,
            #[cfg(not(unix))]
            lock: std::sync::Mutex::new(()),
            len: 0,
            error: None,
        }
    }

    fn write_words(&mut self, words: &[u64]) -> Option<u64> {
        if self.error.is_some() {
            return None;
        }
        let bytes = (words.len() as u64).checked_mul(8)?;
        if let Err(err) = self.budget.reserve_tree(bytes) {
            self.error.get_or_insert_with(|| err.to_string());
            return None;
        }
        if self.file.is_none() {
            match history::scratch(self.budget.dir()) {
                Ok(file) => {
                    eprintln!("danger: storing older state rows in a temporary file in {}", self.budget.dir().display());
                    self.file = Some(file);
                }
                Err(err) => {
                    self.budget.release_tree(bytes);
                    self.error.get_or_insert_with(|| err.to_string());
                    return None;
                }
            }
        }
        let file = self.file.as_mut().expect("opened above");
        let mut write_all = || -> std::io::Result<()> {
            file.seek(SeekFrom::End(0))?;
            let mut buf = [0u8; 4096];
            for chunk in words.chunks(512) {
                let out = &mut buf[..chunk.len() * 8];
                for (dst, &w) in out.as_chunks_mut::<8>().0.iter_mut().zip(chunk) {
                    dst.copy_from_slice(&w.to_le_bytes());
                }
                file.write_all(out)?;
            }
            Ok(())
        };
        if let Err(err) = write_all() {
            self.budget.release_tree(bytes);
            self.error.get_or_insert_with(|| err.to_string());
            return None;
        }
        let offset = self.len;
        self.len += bytes;
        Some(offset)
    }

    #[inline]
    fn read_words<const N: usize>(&self, offset: u64) -> Option<[u64; N]> {
        debug_assert!(N <= 4);
        let mut buf = [0u8; 32];
        let slice = &mut buf[..N * 8];
        let file = self.file.as_ref()?;
        #[cfg(unix)]
        std::os::unix::fs::FileExt::read_exact_at(file, slice, offset).ok()?;
        #[cfg(not(unix))]
        {
            let _guard = self.lock.lock().unwrap_or_else(|e| e.into_inner());
            let mut reader = file;
            reader.seek(SeekFrom::Start(offset)).ok()?;
            std::io::Read::read_exact(&mut reader, slice).ok()?;
        }
        Some(std::array::from_fn(|k| u64::from_le_bytes(slice[k * 8..(k + 1) * 8].try_into().unwrap())))
    }
}

impl Drop for TreeSpill {
    fn drop(&mut self) {
        self.budget.release_tree(self.len);
    }
}

enum Chunk {
    Mem(Vec<AtomicU64>),
    Disk(u64),
}

/// Words kept in chunks that never move, so that adding to them never copies what is there or asks
/// for as much room again. Full chunks may spill to [`TreeSpill`].
struct Chunks {
    chunks: Vec<Chunk>,
    len: Taken,
    ram_chunks: usize,
    next_spill: usize,
}

impl Chunks {
    fn new() -> Self {
        Chunks { chunks: Vec::new(), len: Taken(AtomicUsize::new(0)), ram_chunks: 0, next_spill: 0 }
    }

    fn len(&self) -> usize {
        self.len.0.load(Ordering::Relaxed)
    }

    /// The `N` words from `at`, where `N` divides `CHUNK` and `at` is a multiple of it.
    #[inline]
    fn get<const N: usize>(&self, at: usize, spill: Option<&TreeSpill>) -> Option<[u64; N]> {
        match self.chunks.get(at / CHUNK)? {
            Chunk::Mem(mem) => {
                let words: &[AtomicU64; N] = mem.get(at % CHUNK..at % CHUNK + N)?.try_into().ok()?;
                Some(std::array::from_fn(|k| words[k].load(Ordering::Relaxed)))
            }
            Chunk::Disk(off) => spill?.read_words::<N>(off + (at % CHUNK) as u64 * 8),
        }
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
            match self.len.0.compare_exchange_weak(len, len + TAKE * each, Ordering::Relaxed, Ordering::Relaxed) {
                Ok(_) => return Some((len / each) as u32..(len / each + TAKE) as u32),
                Err(now) => len = now,
            }
        }
        None
    }

    /// Sets the words from `at`, whose number the caller has taken and no table names yet.
    #[inline]
    fn set<const N: usize>(&self, at: usize, words: &[u64; N]) {
        let Chunk::Mem(mem) = &self.chunks[at / CHUNK] else {
            unreachable!("writing to spilled chunk");
        };
        let kept = &mem[at % CHUNK..][..N];
        kept.iter().zip(words).for_each(|(kept, word)| kept.store(*word, Ordering::Relaxed));
    }

    /// Makes room if there is none.
    fn grow(&mut self, may_take: fn(u64) -> bool) -> bool {
        !self.is_full() || self.add_chunk(may_take)
    }

    fn add_chunk(&mut self, may_take: fn(u64) -> bool) -> bool {
        let mut chunk = Vec::new();
        if !may_take(CHUNK as u64 * 8) || chunk.try_reserve_exact(CHUNK).is_err() || self.chunks.try_reserve(1).is_err() {
            return false;
        }
        chunk.resize_with(CHUNK, || AtomicU64::new(0));
        self.chunks.push(Chunk::Mem(chunk));
        self.ram_chunks += 1;
        true
    }

    fn spill_oldest(&mut self, spill: &mut TreeSpill) -> Option<u64> {
        while let Some(Chunk::Disk(_)) = self.chunks.get(self.next_spill) {
            self.next_spill += 1;
        }
        let idx = self.next_spill;
        if idx >= self.chunks.len() || (idx + 1) * CHUNK > self.len() {
            return None;
        }
        let Chunk::Mem(mem) = &self.chunks[idx] else {
            return None;
        };
        let words: Vec<u64> = mem.iter().map(|a| a.load(Ordering::Relaxed)).collect();
        let off = spill.write_words(&words)?;
        self.chunks[idx] = Chunk::Disk(off);
        self.ram_chunks -= 1;
        self.next_spill = idx + 1;
        Some(CHUNK as u64 * 8)
    }

    fn spill_and_recycle(&mut self, spill: &mut TreeSpill) -> bool {
        while let Some(Chunk::Disk(_)) = self.chunks.get(self.next_spill) {
            self.next_spill += 1;
        }
        let idx = self.next_spill;
        if idx >= self.chunks.len() || (idx + 1) * CHUNK > self.len() || self.chunks.try_reserve(1).is_err() {
            return false;
        }
        let Chunk::Mem(mem) = &self.chunks[idx] else {
            return false;
        };
        let words: Vec<u64> = mem.iter().map(|a| a.load(Ordering::Relaxed)).collect();
        let Some(off) = spill.write_words(&words) else {
            return false;
        };
        let Chunk::Mem(mut buf) = std::mem::replace(&mut self.chunks[idx], Chunk::Disk(off)) else {
            unreachable!("checked Mem above");
        };
        for w in &mut buf {
            *w.get_mut() = 0;
        }
        self.chunks.push(Chunk::Mem(buf));
        self.next_spill = idx + 1;
        true
    }

    fn bytes(&self) -> usize {
        self.ram_chunks * CHUNK * 8
    }
}

/// A count that threads write often, in a cache line of its own, so that they do not take what is next to it from
/// the threads that read that.
#[repr(align(64))]
struct Taken(AtomicUsize);

#[inline]
fn is_full(slots: usize, taken: usize, dense: bool) -> bool {
    if dense {
        (taken + 1) * 20 > slots * 17
    } else {
        (taken + 1) * 4 > slots * 3
    }
}

#[inline]
fn is_nearly_full(slots: usize, taken: usize, dense: bool) -> bool {
    if dense {
        (taken + 1) * 5 > slots * 4
    } else {
        (taken + 1) * 64 > slots * 47
    }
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

/// A compact hash table of 32-bit slots, allocated lazily on first insert. Each slot holds a
/// number plus one in its low `bits`, and as much of the hash as fits above it; zero is empty.
/// When `dense` is true (single-writer `root_table`), higher load thresholds are used.
struct Slim {
    shards: Vec<Vec<AtomicU32>>,
    taken: Vec<Taken>,
    bits: u32,
    dense: bool,
}

impl Slim {
    fn new() -> Self {
        Slim { shards: Vec::new(), taken: Vec::new(), bits: CHUNK.ilog2() + 1, dense: false }
    }

    fn new_dense() -> Self {
        Slim { shards: Vec::new(), taken: Vec::new(), bits: ROOT_CHUNK.ilog2() + 1, dense: true }
    }

    #[inline]
    fn shard(hash: u64) -> usize {
        hash as usize % SHARDS
    }

    /// The slot at which a search starts, and what a slot of this hash has above the number.
    #[inline]
    fn start(&self, hash: u64, slots: usize) -> (usize, u32) {
        start_in(self.bits, hash, slots)
    }

    /// Lock-free lookup. Returns `Some(number)` if present and `same(number)` holds.
    #[inline]
    fn find(&self, hash: u64, same: impl Fn(u32) -> bool) -> Option<u32> {
        if self.shards.is_empty() {
            return None;
        }
        let slots = &self.shards[Self::shard(hash)];
        if slots.is_empty() {
            return None;
        }
        let (mut at, tag) = self.start(hash, slots.len());
        loop {
            let slot = slots[at].load(Ordering::Acquire);
            if slot == 0 {
                return None;
            }
            let number = (slot & ((1 << self.bits) - 1)) - 1;
            if (slot ^ tag) >> self.bits == 0 && same(number) {
                return Some(number);
            }
            at = if at + 1 == slots.len() { 0 } else { at + 1 };
        }
    }

    /// Single-writer check whether `put_atomic(hash, number)` is guaranteed to succeed without growing.
    #[inline]
    fn can_put(&self, hash: u64, number: u32) -> bool {
        if self.shards.is_empty() || !self.holds(number) {
            return false;
        }
        let shard = Self::shard(hash);
        let (slots, taken) = (&self.shards[shard], &self.taken[shard].0);
        !slots.is_empty() && !is_full(slots.len(), taken.load(Ordering::Relaxed), self.dense)
    }

    /// Single-writer insert paired with lock-free [`Slim::find`] readers.
    #[inline]
    fn put_atomic(&self, hash: u64, number: u32) -> bool {
        if !self.can_put(hash, number) {
            return false;
        }
        let shard = Self::shard(hash);
        let (slots, taken) = (&self.shards[shard], &self.taken[shard].0);
        let (mut at, tag) = self.start(hash, slots.len());
        while slots[at].load(Ordering::Relaxed) != 0 {
            at = if at + 1 == slots.len() { 0 } else { at + 1 };
        }
        slots[at].store(tag | (number + 1), Ordering::Release);
        taken.fetch_add(1, Ordering::Relaxed);
        true
    }

    /// Concurrent find-or-add used for blocks, nodes, and internal pairs.
    #[inline]
    fn find_or_add(&self, hash: u64, same: impl Fn(u32) -> bool, next: impl FnOnce() -> Option<u32>, need: Need) -> Result<(u32, bool), Need> {
        if self.shards.is_empty() {
            return Err(need);
        }
        let shard = Self::shard(hash);
        let (slots, taken) = (&self.shards[shard], &self.taken[shard].0);
        if slots.is_empty() {
            return Err(need);
        }
        let (mut at, tag) = self.start(hash, slots.len());
        let mut next = Some(next);
        let mut new = 0;
        loop {
            let mut slot = slots[at].load(Ordering::Acquire);
            if slot == 0 {
                if let Some(next) = next.take() {
                    if is_full(slots.len(), taken.load(Ordering::Relaxed), self.dense) {
                        return Err(need);
                    }
                    new = next().ok_or(need)?;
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

    /// Allocates shards lazily on first use.
    fn init_shards(&mut self, per_shard: usize, may_take: fn(u64) -> bool) -> bool {
        let total = SHARDS * per_shard;
        if !may_take(total as u64 * 4) {
            return false;
        }
        let mut shards = Vec::with_capacity(SHARDS);
        for _ in 0..SHARDS {
            let mut slots = Vec::new();
            if slots.try_reserve_exact(per_shard).is_err() {
                return false;
            }
            slots.resize_with(per_shard, || AtomicU32::new(0));
            shards.push(slots);
        }
        self.shards = shards;
        self.taken = (0..SHARDS).map(|_| Taken(AtomicUsize::new(0))).collect();
        true
    }

    /// Makes room where there is none, or soon none, for numbers less than `most`. `hash` gives the
    /// hash of each number less than `len` that is in use. The old slots go before the new ones come.
    fn grow(&mut self, may_take: fn(u64) -> bool, ample: bool, most: usize, len: usize, hash: impl Fn(u32) -> Option<u64> + Sync) -> bool {
        if self.shards.is_empty() {
            let bits = most.max(2).ilog2().min(30) + 1;
            if !self.init_shards(256, may_take) {
                return false;
            }
            self.bits = bits;
            return true;
        }
        let taken: Vec<usize> = self.taken.iter().map(|taken| taken.0.load(Ordering::Relaxed)).collect();
        let double_below = if ample { 65536 } else { 4096 };
        let mut sizes: Vec<usize> = self.shards.iter().zip(&taken).map(|(slots, &taken)| match slots.len() {
            had if !is_nearly_full(had, taken, self.dense) => had,
            had if had < double_below => had * 2,
            had => had + had / 2,
        }).collect();
        let more = sizes.iter().sum::<usize>() - self.shards.iter().map(Vec::len).sum::<usize>();
        let fits = most < 1 << self.bits;
        let grown = more == 0 || may_take(more as u64 * 4);
        if !grown {
            sizes = self.shards.iter().map(Vec::len).collect();
        }
        let has_room = sizes.iter().zip(&taken).all(|(&size, &taken)| !is_full(size, taken, self.dense));
        // Numbers that need more bits need no more room, unless the table is already full.
        if (!fits && !has_room) || (fits && (more == 0 || !grown)) {
            return has_room;
        }
        self.shards.iter_mut().for_each(|slots| *slots = Vec::new());
        self.bits = (most * 2).max(2).ilog2().min(30) + 1;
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
        let threads = super::threads().min(SHARDS);
        if len < 1 << 16 || threads < 2 {
            let mut batch = Vec::with_capacity(BATCH);
            for first in (0..len as u32).step_by(BATCH) {
                batch.clear();
                batch.extend((first..(first + BATCH as u32).min(len as u32)).filter_map(|number| Some((hash(number)?, number))));
                std::hint::black_box(batch.iter().fold(0, |all, &(hash, _)| {
                    let slots = &self.shards[Self::shard(hash)];
                    all | slots[self.start(hash, slots.len()).0].load(Ordering::Relaxed)
                }));
                batch.iter().for_each(|&(hash, number)| self.put(hash, number));
            }
        } else {
            self.rehash(len, &hash, threads);
        }
        has_room
    }

    /// Allocates and populates a fresh dense table for `count` consecutive numbers `0..count`.
    fn fill_for(&mut self, count: usize, may_take: fn(u64) -> bool, hash: impl Fn(u32) -> Option<u64> + Sync) -> bool {
        if count == 0 {
            return true;
        }
        let target_total = count.saturating_mul(13).div_ceil(10);
        let per_shard = target_total.div_ceil(SHARDS).max(256);
        if !self.init_shards(per_shard, may_take) {
            return false;
        }
        self.bits = count.max(2).ilog2().min(30) + 1;
        let threads = super::threads().min(SHARDS);
        if count < 1 << 16 || threads < 2 {
            for number in 0..count as u32 {
                if let Some(h) = hash(number) {
                    let shard = Self::shard(h);
                    self.put(h, number);
                    *self.taken[shard].0.get_mut() += 1;
                }
            }
        } else {
            self.rehash(count, &hash, threads);
        }
        true
    }

    /// Puts every number less than `len` that is in use in its slot, `threads` at a time: each pass
    /// hashes a window of numbers on all of them, then each has some shards to itself. A window's
    /// buckets take a few pages a shard, so the passes need no room to speak of.
    fn rehash(&mut self, len: usize, hash: &(impl Fn(u32) -> Option<u64> + Sync), threads: usize) {
        const WINDOW: usize = 1 << 21;
        let bits = self.bits;
        let count_taken = self.taken.iter().all(|t| t.0.load(Ordering::Relaxed) == 0);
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
                                    mine[Self::shard(hash)].push((hash, number));
                                }
                            }
                            mine
                        })
                    })
                    .collect();
                parts.into_iter().map(|part| part.join().unwrap()).collect()
            });
            let mut shards: Vec<Option<&mut Vec<AtomicU32>>> = self.shards.iter_mut().map(Some).collect();
            let mut added = vec![0usize; SHARDS];
            let shard_counts: Vec<Vec<(usize, usize)>> = std::thread::scope(|scope| {
                let parts: Vec<_> = (0..threads)
                    .map(|t| {
                        let mine: Vec<(usize, &mut Vec<AtomicU32>)> = (t..SHARDS).step_by(threads).map(|s| (s, shards[s].take().expect("each shard goes to one thread"))).collect();
                        let buckets = &buckets;
                        scope.spawn(move || {
                            let mut counts = Vec::with_capacity(mine.len());
                            for (s, slots) in mine {
                                let mut n = 0usize;
                                for one in buckets.iter() {
                                    for &(hash, number) in &one[s] {
                                        put_in(slots, bits, hash, number);
                                        n += 1;
                                    }
                                }
                                counts.push((s, n));
                            }
                            counts
                        })
                    })
                    .collect();
                parts.into_iter().map(|part| part.join().unwrap()).collect()
            });
            if count_taken {
                for (s, n) in shard_counts.into_iter().flatten() {
                    added[s] += n;
                }
                for (s, n) in added.into_iter().enumerate() {
                    self.taken[s].0.fetch_add(n, Ordering::Relaxed);
                }
            }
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
        let shard = Self::shard(hash);
        let (mut at, tag) = self.start(hash, self.shards[shard].len());
        let slots = &mut self.shards[shard];
        while *slots[at].get_mut() != 0 {
            at = if at + 1 == slots.len() { 0 } else { at + 1 };
        }
        *slots[at].get_mut() = tag | (number + 1);
    }

    fn growth_bytes(&self) -> u64 {
        if self.shards.is_empty() {
            return (SHARDS * 256 * 4) as u64;
        }
        let more: usize = self
            .shards
            .iter()
            .zip(&self.taken)
            .map(|(slots, taken)| match slots.len() {
                had if !is_nearly_full(had, taken.0.load(Ordering::Relaxed), self.dense) => 0,
                had if had < 4096 => had,
                had => had / 4,
            })
            .sum();
        (more as u64) * 4
    }

    fn clear_and_widen(&mut self, most: usize) {
        for slots in &mut self.shards {
            for slot in slots.iter_mut() {
                *slot.get_mut() = 0;
            }
        }
        for taken in &mut self.taken {
            *taken.0.get_mut() = 0;
        }
        if most >= 1 << self.bits {
            self.bits = (most * 2).max(2).ilog2().min(30) + 1;
        }
    }

    fn bytes(&self) -> usize {
        self.shards.iter().map(|slots| slots.capacity() * 4).sum()
    }
}

/// A sealed chunk of `ROOT_CHUNK` root pairs, each compressed to the bit widths its own chunk needs.
/// Heights that equal `base_height` take zero bits; exceptions are stored sparsely by local offset.
struct PackedPairs {
    left: Near,
    right: Near,
    heights: Box<[(u16, u8)]>,
    base_height: u8,
}

impl PackedPairs {
    fn of_slice(pairs: &[u64], base_height: u8) -> Option<Self> {
        let left = Near::of(pairs.iter().map(|&p| (p >> 32) & u64::from(CHILD_MASK))).ok()?;
        let right = Near::of(pairs.iter().map(|&p| p & u64::from(CHILD_MASK))).ok()?;
        let heights: Box<[(u16, u8)]> = pairs
            .iter()
            .enumerate()
            .filter_map(|(i, &p)| {
                let h = pair_height(p);
                (h != base_height).then_some((i as u16, h))
            })
            .collect();
        Some(PackedPairs { left, right, heights, base_height })
    }

    fn of_atomics(pairs: &[AtomicU64], base_height: u8) -> Option<Self> {
        let left = Near::of(pairs.iter().map(|p| (p.load(Ordering::Relaxed) >> 32) & u64::from(CHILD_MASK))).ok()?;
        let right = Near::of(pairs.iter().map(|p| p.load(Ordering::Relaxed) & u64::from(CHILD_MASK))).ok()?;
        let heights: Box<[(u16, u8)]> = pairs
            .iter()
            .enumerate()
            .filter_map(|(i, p)| {
                let h = pair_height(p.load(Ordering::Relaxed));
                (h != base_height).then_some((i as u16, h))
            })
            .collect();
        Some(PackedPairs { left, right, heights, base_height })
    }

    #[inline]
    fn get(&self, at: usize) -> u64 {
        let left = self.left.get(at) as u32;
        let right = self.right.get(at) as u32;
        let h = if self.heights.is_empty() {
            self.base_height
        } else {
            self.heights.binary_search_by_key(&(at as u16), |&(i, _)| i).map_or(self.base_height, |k| self.heights[k].1)
        };
        pair_of(left, right, h)
    }

    fn bytes(&self) -> usize {
        std::mem::size_of::<Self>() + self.left.bytes() + self.right.bytes() + self.heights.len() * std::mem::size_of::<(u16, u8)>()
    }
}

enum RootChunk {
    Packed(PackedPairs),
    Disk(u64),
}

/// Admitted root pairs indexed directly by sequential state ID. Sealed chunks are immutable and
/// bit-packed (or spilled to [`TreeSpill`]); the active tail `last` is pre-allocated to one or
/// more times `ROOT_CHUNK` while it is empty so its buffer never moves while workers read it after an `Acquire` load from
/// `root_table`.
struct Roots {
    base_height: u8,
    chunks: Vec<RootChunk>,
    last: Vec<AtomicU64>,
    len: Taken,
    chunk_bytes: usize,
    next_spill: usize,
}

impl Roots {
    fn new(base_height: u8) -> Self {
        Roots { base_height, chunks: Vec::new(), last: Vec::new(), len: Taken(AtomicUsize::new(0)), chunk_bytes: 0, next_spill: 0 }
    }

    #[inline]
    fn len(&self) -> usize {
        self.len.0.load(Ordering::Relaxed)
    }

    #[inline]
    fn sealed(&self) -> usize {
        self.chunks.len() * ROOT_CHUNK
    }

    /// Reads the root pair at `id` for callers that already synchronized with admission (either via
    /// an `Acquire` load from `root_table` or after checking `id < self.len()` with `Acquire`).
    #[inline]
    fn get_unchecked(&self, id: u32, spill: Option<&TreeSpill>) -> Option<u64> {
        let id = id as usize;
        let sealed = self.sealed();
        if id < sealed {
            match &self.chunks[id / ROOT_CHUNK] {
                RootChunk::Packed(packed) => Some(packed.get(id % ROOT_CHUNK)),
                RootChunk::Disk(off) => spill?.read_words::<1>(off + (id % ROOT_CHUNK) as u64 * 8).map(|[pair]| pair),
            }
        } else {
            let at = id - sealed;
            self.last.get(at).map(|slot| slot.load(Ordering::Relaxed))
        }
    }

    #[inline]
    fn get(&self, id: u32, spill: Option<&TreeSpill>) -> Option<u64> {
        ((id as usize) < self.len.0.load(Ordering::Acquire)).then(|| self.get_unchecked(id, spill)).flatten()
    }

    #[inline]
    fn tail_has_room(&self, id: usize) -> bool {
        !self.last.is_empty() && id >= self.sealed() && id - self.sealed() < self.last.len()
    }

    /// Makes room for more roots after the sealed ones. With `ample` memory a tail that is empty gets longer
    /// as there are more roots, up to an eighth of them.
    fn ensure_last(&mut self, may_take: fn(u64) -> bool, ample: bool) -> bool {
        let had = self.last.len();
        let at_once = if ample && self.len() == self.sealed() { (self.chunks.len() / 8).clamp(1, MOST_AT_ONCE) } else { 1 };
        let want = at_once * ROOT_CHUNK;
        if had >= want {
            return true;
        }
        let mut last = Vec::new();
        if !may_take((want - had) as u64 * 8) || last.try_reserve_exact(want).is_err() {
            return had > 0;
        }
        last.resize_with(want, || AtomicU64::new(0));
        self.last = last;
        true
    }

    /// Whether the tail is not full yet, so that there is nothing to seal.
    fn is_open(&self) -> bool {
        self.len() - self.sealed() < self.last.len().max(ROOT_CHUNK)
    }

    /// Seals a full tail. False if there is no room, and nothing has changed then.
    fn seal(&mut self, may_take: fn(u64) -> bool) -> bool {
        if self.is_open() {
            return true;
        }
        let Some(packed) = self.last.chunks(ROOT_CHUNK).map(|pairs| PackedPairs::of_atomics(pairs, self.base_height)).collect::<Option<Vec<_>>>() else {
            return false;
        };
        let bytes = packed.iter().map(PackedPairs::bytes).sum::<usize>();
        if !may_take(bytes as u64) || self.chunks.try_reserve(packed.len()).is_err() {
            return false;
        }
        self.chunk_bytes += bytes;
        self.chunks.extend(packed.into_iter().map(RootChunk::Packed));
        true
    }

    fn seal_to_disk(&mut self, spill: &mut TreeSpill) -> bool {
        if self.is_open() {
            return true;
        }
        if self.chunks.try_reserve(self.last.len() / ROOT_CHUNK).is_err() {
            return false;
        }
        let write = |pairs: &[AtomicU64]| spill.write_words(&pairs.iter().map(|p| p.load(Ordering::Relaxed)).collect::<Vec<_>>());
        let Some(written) = self.last.chunks(ROOT_CHUNK).map(write).collect::<Option<Vec<_>>>() else {
            return false;
        };
        self.chunks.extend(written.into_iter().map(RootChunk::Disk));
        true
    }

    fn spill_oldest(&mut self, spill: &mut TreeSpill) -> Option<u64> {
        while let Some(RootChunk::Disk(_)) = self.chunks.get(self.next_spill) {
            self.next_spill += 1;
        }
        let idx = self.next_spill;
        let Some(RootChunk::Packed(packed)) = self.chunks.get(idx) else {
            return None;
        };
        let pairs: Vec<u64> = (0..ROOT_CHUNK).map(|i| packed.get(i)).collect();
        let freed = packed.bytes();
        let off = spill.write_words(&pairs)?;
        self.chunks[idx] = RootChunk::Disk(off);
        self.chunk_bytes = self.chunk_bytes.saturating_sub(freed);
        self.next_spill = idx + 1;
        Some(freed as u64)
    }

    fn fill_from(&mut self, parts: &[Vec<u64>], may_take: fn(u64) -> bool) -> bool {
        let mut tail = Vec::with_capacity(ROOT_CHUNK);
        for part in parts {
            for &pair in part {
                tail.push(pair);
                if tail.len() == ROOT_CHUNK {
                    let Some(packed) = PackedPairs::of_slice(&tail, self.base_height) else { return false };
                    let bytes = packed.bytes();
                    if !may_take(bytes as u64) || self.chunks.try_reserve(1).is_err() {
                        return false;
                    }
                    self.chunk_bytes += bytes;
                    self.chunks.push(RootChunk::Packed(packed));
                    tail.clear();
                }
            }
        }
        let total = self.chunks.len() * ROOT_CHUNK + tail.len();
        if !tail.is_empty() {
            if !self.ensure_last(may_take, false) {
                return false;
            }
            for (slot, &pair) in self.last.iter().zip(&tail) {
                slot.store(pair, Ordering::Relaxed);
            }
        }
        self.len.0.store(total, Ordering::Release);
        true
    }

    fn bytes(&self) -> usize {
        self.chunk_bytes + self.last.capacity() * 8
    }
}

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
    let h = u64::from(leaves.ilog2());
    (h & 3) << 62 | (h >> 2) << 30
}

#[inline]
fn pair_height(pair: u64) -> u8 {
    ((pair >> 62) | ((pair >> 30 & 3) << 2)) as u8
}

#[inline]
fn pair_of(left: u32, right: u32, h: u8) -> u64 {
    let h = u64::from(h);
    (u64::from(left) << 32) | u64::from(right) | ((h & 3) << 62) | ((h >> 2) << 30)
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

/// A state's tree, as the number of each leaf and node from the leaves up to the root, and its row
/// with its length before it and zeros after it.
#[derive(Default)]
pub(crate) struct Read {
    padded: Vec<u64>,
    /// The same words as the leaves have them, if the tree has an order of its own.
    ordered: Vec<u64>,
    numbers: Vec<u32>,
    /// The admitted state ID when read via `read_state_over`, enabling O(1) self-loop detection.
    state: Option<u32>,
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

/// What a thread needs of its own to add to the tree: numbers that it has taken, and room to work in.
#[derive(Default)]
pub(super) struct Room {
    blocks: Range<u32>,
    nodes: Range<u32>,
    pairs: Range<u32>,
    numbers: Vec<u32>,
    ordered: Vec<u64>,
    recent: Recent,
    recent_roots: Recent,
    recent_blocks: RecentBlocks,
    recent_nodes: RecentNodes,
    /// The tree that the numbers are of.
    age: u32,
    /// Bumped whenever a chunk spills so workers drop stale reserved ranges.
    epoch: u32,
}

#[derive(Default)]
struct RecentBlocks(Vec<([u64; LEAF], u32)>);

impl RecentBlocks {
    #[inline]
    fn or_add(&mut self, block: [u64; LEAF], hash: u64, add: impl FnOnce() -> Result<u32, Need>) -> Result<u32, Need> {
        if self.0.is_empty() {
            self.0.resize(RECENT_BLOCKS, ([0; LEAF], NONE));
        }
        let at = (hash as usize) & (RECENT_BLOCKS - 1);
        let kept = &mut self.0[at];
        if kept.0 == block && kept.1 != NONE {
            return Ok(kept.1);
        }
        let id = add()?;
        *kept = (block, id);
        Ok(id)
    }
}

#[derive(Default)]
struct RecentNodes(Vec<([u64; NODE], u32)>);

impl RecentNodes {
    #[inline]
    fn or_add(&mut self, node: [u64; NODE], hash: u64, add: impl FnOnce() -> Result<u32, Need>) -> Result<u32, Need> {
        if self.0.is_empty() {
            self.0.resize(RECENT_NODES, ([u64::MAX; NODE], NONE));
        }
        let at = (hash as usize) & (RECENT_NODES - 1);
        let kept = &mut self.0[at];
        if kept.0 == node && kept.1 != NONE {
            return Ok(kept.1);
        }
        let id = add()?;
        *kept = (node, id);
        Ok(id)
    }
}

/// Direct-mapped cache of pairs that a thread looked up last, with their numbers.
#[derive(Default)]
struct Recent(Vec<(u64, u32)>);

impl Recent {
    /// Returns the cached number for `pair`, or invokes `add` on miss and caches the result.
    #[inline]
    fn or_add(&mut self, pair: u64, add: impl FnOnce() -> Result<u32, Need>) -> Result<u32, Need> {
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

    /// Caches only confirmed hits (used for admitted root pairs -> state IDs).
    #[inline]
    fn find_or(&mut self, pair: u64, find: impl FnOnce() -> Option<u32>) -> Option<u32> {
        if self.0.is_empty() {
            self.0.resize(RECENT, (u64::MAX, NONE));
        }
        let at = (pair.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - RECENT.ilog2())) as usize;
        let kept = &mut self.0[at];
        if kept.0 == pair {
            return Some(kept.1);
        }
        let id = find()?;
        *kept = (pair, id);
        Some(id)
    }
}

/// The tree that threads read and add to.
pub(super) struct Shared {
    tree: RwLock<Tree>,
    /// Whether the tree could not grow. It does not try again.
    full: AtomicBool,
    /// Whether nothing is added any more.
    over: AtomicBool,
    /// Number of threads waiting on or holding the write lock.
    writer_waiting: AtomicUsize,
    /// How many trees the search had before this one.
    age: u32,
}

impl Shared {
    pub fn new(tree: Tree) -> Self {
        Shared {
            tree: RwLock::new(tree),
            full: AtomicBool::new(false),
            over: AtomicBool::new(false),
            writer_waiting: AtomicUsize::new(0),
            age: 0,
        }
    }

    pub fn read(&self) -> RwLockReadGuard<'_, Tree> {
        self.tree.read().unwrap_or_else(|e| e.into_inner())
    }

    fn write_tree(&self) -> std::sync::RwLockWriteGuard<'_, Tree> {
        self.writer_waiting.fetch_add(1, Ordering::Relaxed);
        let guard = self.tree.write().unwrap_or_else(|e| e.into_inner());
        self.writer_waiting.fetch_sub(1, Ordering::Relaxed);
        guard
    }

    #[inline]
    pub fn writer_waiting(&self) -> bool {
        self.writer_waiting.load(Ordering::Relaxed) != 0
    }

    #[inline]
    pub fn is_stopped(&self) -> bool {
        self.full.load(Ordering::Relaxed) || self.over.load(Ordering::Relaxed)
    }

    /// Forgets all lookup tables once the search is over. Rows are still read back by state ID.
    pub fn finish(&self) {
        self.over.store(true, Ordering::Relaxed);
        let mut tree = self.write_tree();
        (tree.block_table, tree.node_table, tree.pair_table, tree.root_table) = (Slim::new(), Slim::new(), Slim::new(), Slim::new_dense());
    }

    /// The tree for a thread that reads and adds for a while. It may not call `read` at the same time.
    pub fn reading<'a>(&'a self, room: &'a mut Room) -> Reading<'a> {
        if room.age != self.age {
            *room = Room { age: self.age, ..Room::default() };
        }
        let tree = self.read();
        sync_room(room, &tree);
        Reading { tree: Some(tree), shared: self, room }
    }

    /// Adds a row's leaves and internal nodes, returning its root. None if there is no room.
    #[cfg_attr(not(test), allow(dead_code))]
    pub fn add(&self, row: &[u64]) -> Option<Root> {
        Some(self.reading(&mut Room::default()).add(row, None)?.root)
    }

    /// Admits `root` as sequential state `id` (single writer: only the search thread calls this).
    /// Returns `false` if the tree ran out of room, leaving `roots` and `root_table` unchanged.
    pub fn admit_root(&self, id: u32, root: Root) -> bool {
        let Root::Pair(pair) = root else { return false };
        if self.is_stopped() {
            return false;
        }
        if self.read().try_admit_root(id, Root::Pair(pair)) {
            return true;
        }
        self.admit_root_slow(id, Root::Pair(pair))
    }

    pub fn admit_root_slow(&self, id: u32, root: Root) -> bool {
        let Root::Pair(pair) = root else { return false };
        if self.is_stopped() {
            return false;
        }
        let hash = hash_block(&[pair]);
        let mut tree = self.write_tree();
        if self.is_stopped() || id as usize != tree.roots.len() {
            return false;
        }
        if tree.try_admit_root(id, Root::Pair(pair)) {
            return true;
        }
        let may_take = tree.may_take;
        let sealed = if tree.roots.seal(may_take) {
            true
        } else if tree.spill.is_some() {
            let need = tree.roots.last.len() as u64 * 8;
            tree.reclaim(need);
            if tree.roots.seal(may_take) {
                true
            } else {
                let tree = &mut *tree;
                let spill = tree.spill.as_mut().expect("checked Some above");
                tree.roots.seal_to_disk(spill)
            }
        } else {
            false
        };
        if !sealed {
            self.full.store(true, Ordering::Relaxed);
            return false;
        }
        let ample = tree.has_ample_memory();
        let tail_ready = if tree.roots.ensure_last(may_take, ample) {
            true
        } else if tree.spill.is_some() {
            tree.reclaim(ROOT_CHUNK as u64 * 8);
            if tree.roots.ensure_last(may_take, false) {
                true
            } else {
                if tree.exact {
                    tree.freeze_dedup();
                }
                if tree.roots.ensure_last(may_take, false) {
                    true
                } else {
                    tree.drop_aux_tables();
                    tree.roots.ensure_last(may_take, false)
                }
            }
        } else {
            false
        };
        if !tail_ready {
            self.full.store(true, Ordering::Relaxed);
            return false;
        }
        if tree.exact {
            let len = tree.roots.len();
            let need_table = tree.root_table.shards.is_empty()
                || !tree.root_table.holds(id)
                || tree.root_table.shards.iter().zip(&tree.root_table.taken).any(|(s, t)| is_nearly_full(s.len(), t.0.load(Ordering::Relaxed), true));
            if need_table {
                let grow_root = |tree: &mut Tree| {
                    let ample = tree.has_ample_memory();
                    let roots = &tree.roots;
                    let spill = tree.spill.as_ref();
                    let most = (len + 1).max(roots.sealed() + roots.last.len());
                    tree.root_table.grow(tree.may_take, ample, most, len, |state| roots.get_unchecked(state, spill).map(|p| hash_block(&[p])))
                };
                if !grow_root(&mut tree) {
                    if tree.spill.is_some() {
                        let need = tree.root_table.growth_bytes();
                        tree.reclaim(need);
                        if tree.spill.as_ref().is_some_and(|s| s.error.is_some()) {
                            self.full.store(true, Ordering::Relaxed);
                            return false;
                        }
                        if !grow_root(&mut tree) {
                            tree.freeze_dedup();
                        }
                    } else {
                        self.full.store(true, Ordering::Relaxed);
                        return false;
                    }
                }
            }
            if tree.exact && !tree.root_table.can_put(hash, id) {
                if tree.spill.is_some() {
                    tree.freeze_dedup();
                } else {
                    self.full.store(true, Ordering::Relaxed);
                    return false;
                }
            }
        }
        let at = id as usize - tree.roots.sealed();
        tree.roots.last[at].store(pair, Ordering::Relaxed);
        tree.roots.len.0.store(id as usize + 1, Ordering::Release);
        !tree.exact || tree.root_table.put_atomic(hash, id)
    }

    /// An order of the words, or of the bytes of a short row, in which the rows of states `0..count`
    /// would share more nodes, if there is one that is worth a new tree.
    pub fn better_order(&self, count: usize) -> Option<Order> {
        let (mut rows, mut leaves, mut internal_nodes, mut internal_pairs) =
            (Vec::with_capacity(count), HashSet::new(), HashSet::new(), HashSet::new());
        for first in (0..count).step_by(1024) {
            let last = (first + 1024).min(count);
            let tree = self.read();
            for id in first..last {
                let Read { padded, numbers, .. } = tree.read_state(id as u32)?;
                let (of_leaves, above) = numbers.split_at(padded.len() / LEAF);
                leaves.extend(of_leaves.iter().copied());
                let mut at_n = 0;
                for (_, level_w, wide) in levels(padded.len() / LEAF) {
                    let next_w = level_w / wide;
                    if next_w > 1 {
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
        let before = leaves.len() as f64 * LEAF_BYTES
            + internal_nodes.len() as f64 * NODE_BYTES
            + internal_pairs.len() as f64 * PAIR_BYTES;
        let width = rows.iter().map(Vec::len).max()?;
        if width <= FEW {
            let mut sample = Sample::new(FEW * 8);
            for mut row in rows {
                row.resize(FEW, 0);
                sample.add(row.into_iter().flat_map(u64::to_le_bytes).map(u64::from));
            }
            let order = sample.order(&[(LEAF * 8, LEAF_BYTES)], before)?;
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
        sample.order(&groups, before).map(Order::Words)
    }

    /// A tree with the same admitted states in `order`, preserving all state IDs. None if no room.
    pub fn reordered(&self, order: Order, threads: usize) -> Option<Self> {
        let old = self.read();
        self.copy_into(&old, Tree::ordered(order, old.may_take), threads)
    }

    /// Builds `into` with states `0..old.root_count()` in parallel, then bulk-packs `roots` and builds
    /// `root_table` once without CAS contention.
    fn copy_into(&self, old: &Tree, into: Tree, threads: usize) -> Option<Self> {
        let count = old.root_count();
        let new = Shared { age: self.age + 1, ..Shared::new(into) };
        let copied = |ids: Range<usize>| {
            let mut room = Room::default();
            let mut read = Read::default();
            let mut all = Vec::with_capacity(ids.len());
            let end = ids.end;
            for first in ids.step_by(1024) {
                let last = (first + 1024).min(end);
                let mut tree = new.reading(&mut room);
                for id in first..last {
                    old.read_state_over(id as u32, &mut read)?;
                    all.push(tree.build_pair(read.words())?);
                }
            }
            Some(all)
        };
        let chunk = count.div_ceil(threads.max(1)).max(1);
        let parts: Vec<Option<Vec<u64>>> = std::thread::scope(|scope| {
            let mut handles = Vec::new();
            let mut first = 0;
            while first < count {
                let last = (first + chunk).min(count);
                handles.push(scope.spawn(move || copied(first..last)));
                first = last;
            }
            handles.into_iter().map(|h| h.join().ok().flatten()).collect()
        });
        let Some(parts) = parts.into_iter().collect::<Option<Vec<_>>>() else {
            new.read().give_back();
            return None;
        };
        let ok = {
            let mut tree = new.tree.write().unwrap_or_else(|e| e.into_inner());
            let tree = &mut *tree;
            let may_take = tree.may_take;
            let packed = tree.roots.fill_from(&parts, may_take);
            if packed {
                let roots = &tree.roots;
                let spill = tree.spill.as_ref();
                tree.root_table.fill_for(count, may_take, |id| roots.get_unchecked(id, spill).map(|p| hash_block(&[p])))
            } else {
                false
            }
        };
        if !ok {
            new.read().give_back();
            return None;
        }
        Some(new)
    }

    fn grow(&self, need: Need) -> bool {
        let grown = !self.full.load(Ordering::Relaxed) && self.write_tree().grow(need);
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

/// A row that the tree has: its root, its state ID if already admitted, and whether the tree still
/// deduplicates roots in memory.
pub(super) struct Added {
    pub root: Root,
    pub known: Option<u32>,
    pub exact: bool,
}

#[inline]
fn sync_room(room: &mut Room, tree: &Tree) {
    if room.epoch != tree.epoch {
        room.blocks = 0..0;
        room.nodes = 0..0;
        room.pairs = 0..0;
        room.epoch = tree.epoch;
    }
}

impl Reading<'_> {
    pub fn tree(&self) -> &Tree {
        self.tree.as_ref().expect("the tree is read again once it has grown")
    }

    #[inline]
    pub fn yield_if_writer_waiting(&mut self) {
        if self.shared.writer_waiting() {
            self.tree = None;
            let tree = self.shared.read();
            sync_room(self.room, &tree);
            self.tree = Some(tree);
        }
    }

    /// Adds a row. With `from`, the tree of the state the step left, only changed blocks and nodes
    /// above them are looked up. None if there is no room, or if the row is wider than any tree may be.
    #[inline]
    pub fn add(&mut self, row: &[u64], from: Option<&Read>) -> Option<Added> {
        loop {
            let tree = self.tree.as_ref().expect("the tree is read again once it has grown");
            if row.len() >= MOST_LEAVES * LEAF || self.shared.over.load(Ordering::Relaxed) {
                return None;
            }
            match tree.add(row, from, self.room) {
                Ok(added) => return Some(added),
                Err(need) => {
                    self.tree = None;
                    let grown = self.shared.grow(need);
                    let tree = self.shared.read();
                    sync_room(self.room, &tree);
                    self.tree = Some(tree);
                    grown.then_some(())?;
                }
            }
        }
    }

    /// Builds a row's leaves and internal nodes and returns its encoded root pair without touching
    /// `root_table` (used during parallel `reordered`).
    fn build_pair(&mut self, row: &[u64]) -> Option<u64> {
        loop {
            let tree = self.tree.as_ref().expect("the tree is read again once it has grown");
            if row.len() >= MOST_LEAVES * LEAF || self.shared.over.load(Ordering::Relaxed) {
                return None;
            }
            match tree.build_pair(row, None, self.room) {
                Ok((pair, _)) => return Some(pair),
                Err(need) => {
                    self.tree = None;
                    let grown = self.shared.grow(need);
                    let tree = self.shared.read();
                    sync_room(self.room, &tree);
                    self.tree = Some(tree);
                    grown.then_some(())?;
                }
            }
        }
    }
}

/// Not in the cache line of the lock that it is in: the search thread writes that for each new state.
#[repr(align(64))]
pub(super) struct Tree {
    /// The fewest leaves a tree has: a power of two.
    least: usize,
    blocks: Chunks,
    block_table: Slim,
    nodes: Chunks,
    node_table: Slim,
    /// Internal pairs only (never root pairs).
    pairs: Chunks,
    pair_table: Slim,
    /// Admitted root pairs indexed by sequential state ID, and their single-writer lookup table.
    roots: Roots,
    root_table: Slim,
    order: Order,
    may_take: fn(u64) -> bool,
    give_back_fn: fn(u64),
    spill: Option<TreeSpill>,
    exact: bool,
    epoch: u32,
}

impl Tree {
    /// A tree for rows of about `width` words. A shorter one has as many leaves, so that it shares nodes
    /// with the others, and a longer one more. Rows that fit one leaf need no node.
    pub fn new(width: usize, may_take: fn(u64) -> bool) -> Self {
        let least = (width + 1).div_ceil(LEAF).next_power_of_two();
        Tree {
            least,
            blocks: Chunks::new(),
            block_table: Slim::new(),
            nodes: Chunks::new(),
            node_table: Slim::new(),
            pairs: Chunks::new(),
            pair_table: Slim::new(),
            roots: Roots::new(least.ilog2() as u8),
            root_table: Slim::new_dense(),
            order: Order::AsItIs,
            may_take,
            give_back_fn: memory::tree_gave_back,
            spill: None,
            exact: true,
            epoch: 0,
        }
    }

    pub(super) fn with_spill(width: usize, may_take: fn(u64) -> bool, give_back_fn: fn(u64), budget: Arc<SpillBudget>) -> Self {
        Tree { give_back_fn, spill: Some(TreeSpill::new(budget)), ..Tree::new(width, may_take) }
    }

    fn ordered(order: Order, may_take: fn(u64) -> bool) -> Self {
        let least = order.len() / LEAF;
        Tree { least, order, roots: Roots::new(least.ilog2() as u8), ..Tree::new(0, may_take) }
    }

    pub fn is_exact(&self) -> bool {
        self.exact
    }

    pub fn has_spilled(&self) -> bool {
        self.spill.as_ref().is_some_and(|s| s.len > 0)
    }

    #[cfg_attr(not(test), allow(dead_code))]
    pub fn spill_bytes(&self) -> u64 {
        self.spill.as_ref().map_or(0, |s| s.len)
    }

    pub fn spill_error(&self) -> Option<String> {
        self.spill.as_ref().and_then(|s| s.error.clone())
    }

    /// Number of admitted states stored in `roots`.
    pub fn root_count(&self) -> usize {
        self.roots.len()
    }

    /// Whether `id` is stored in `roots`.
    pub fn has_state(&self, id: usize) -> bool {
        id < self.roots.len()
    }

    /// Memory taken by admitted root pairs and their lookup table.
    pub fn root_bytes(&self) -> usize {
        self.roots.bytes() + self.root_table.bytes()
    }

    /// Memory taken by leaves, internal nodes, internal pairs, and their tables.
    pub fn bytes(&self) -> usize {
        self.blocks.bytes() + self.block_table.bytes() + self.nodes.bytes() + self.node_table.bytes() + self.pairs.bytes() + self.pair_table.bytes()
    }

    /// Says that this tree goes, for the budget of the next.
    pub fn give_back(&self) {
        (self.give_back_fn)((self.bytes() + self.root_bytes()) as u64);
    }

    /// Whether the tree may take a little more than it needs now: it has no budget and nothing of it is on disk.
    fn has_ample_memory(&self) -> bool {
        !memory::tree_budgeted() && !self.has_spilled()
    }

    fn reclaim(&mut self, target: u64) -> u64 {
        let Some(spill) = self.spill.as_mut() else { return 0 };
        let mut freed = 0u64;
        let mut bumped = false;
        while freed < target && spill.error.is_none() {
            let one = if let Some(b) = self.roots.spill_oldest(spill) {
                b
            } else if let Some(b) = self.pairs.spill_oldest(spill) {
                bumped = true;
                b
            } else if let Some(b) = self.blocks.spill_oldest(spill) {
                bumped = true;
                b
            } else if let Some(b) = self.nodes.spill_oldest(spill) {
                bumped = true;
                b
            } else {
                break;
            };
            freed += one;
        }
        if bumped {
            self.epoch = self.epoch.wrapping_add(1);
        }
        if freed > 0 {
            (self.give_back_fn)(freed);
            if !memory::tree_budgeted() {
                memory::give_back_freed();
            }
        }
        freed
    }

    fn freeze_dedup(&mut self) {
        let freed = self.root_table.bytes() as u64;
        self.exact = false;
        self.root_table = Slim::new_dense();
        if freed > 0 {
            (self.give_back_fn)(freed);
            if !memory::tree_budgeted() {
                memory::give_back_freed();
            }
        }
    }

    fn drop_aux_tables(&mut self) {
        let freed = (self.block_table.bytes() + self.node_table.bytes() + self.pair_table.bytes()) as u64;
        self.block_table = Slim::new();
        self.node_table = Slim::new();
        self.pair_table = Slim::new();
        if freed > 0 {
            (self.give_back_fn)(freed);
            if !memory::tree_budgeted() {
                memory::give_back_freed();
            }
        }
    }

    /// Fast-path root admission without taking the write lock (single writer: search thread only).
    #[inline]
    pub fn try_admit_root(&self, id: u32, root: Root) -> bool {
        let Root::Pair(pair) = root else { return false };
        if id as usize != self.roots.len() {
            return false;
        }
        let hash = hash_block(&[pair]);
        if self.roots.tail_has_room(id as usize)
            && (!self.exact || self.root_table.can_put(hash, id))
        {
            let at = id as usize - self.roots.sealed();
            self.roots.last[at].store(pair, Ordering::Relaxed);
            self.roots.len.0.store(id as usize + 1, Ordering::Release);
            return !self.exact || self.root_table.put_atomic(hash, id);
        }
        false
    }

    /// Looks up a root's admitted state ID.
    #[inline]
    pub fn find_root(&self, root: Root) -> Option<u32> {
        match root {
            Root::Known(id) => Some(id),
            Root::Pair(pair) => self.find_pair(pair),
        }
    }

    #[inline]
    fn find_pair(&self, pair: u64) -> Option<u32> {
        self.root_table.find(hash_block(&[pair]), |id| self.roots.get_unchecked(id, self.spill.as_ref()) == Some(pair))
    }

    /// Whether admitted state `id` equals `root`.
    #[inline]
    pub fn matches_state(&self, id: usize, root: Root) -> bool {
        match root {
            Root::Known(known) => known as usize == id,
            Root::Pair(pair) => {
                if u32::try_from(id).ok().and_then(|id| self.roots.get(id, self.spill.as_ref())) == Some(pair) {
                    return true;
                }
                if self.exact {
                    return false;
                }
                let (Some(a), Some(b)) = (u32::try_from(id).ok().and_then(|id| self.read_state(id)), self.read_root(root)) else {
                    return false;
                };
                a.words() == b.words()
            }
        }
    }

    /// How many leaves the tree of a row of `width` words has: one word says how many follow.
    #[inline]
    fn leaves(&self, width: usize) -> usize {
        (width + 1).div_ceil(LEAF).next_power_of_two().max(self.least)
    }

    #[inline]
    fn block(&self, number: u32) -> Option<[u64; LEAF]> {
        if number == ZERO_BLOCK {
            Some([0; LEAF])
        } else {
            self.blocks.get((number - 1) as usize * LEAF, self.spill.as_ref())
        }
    }

    #[inline]
    fn node(&self, number: u32) -> Option<[u64; NODE]> {
        self.nodes.get(number as usize * NODE, self.spill.as_ref()).map(kept_node)
    }

    #[inline]
    fn pair(&self, number: u32) -> Option<u64> {
        self.pairs.get(number as usize, self.spill.as_ref()).map(kept_pair).map(|[both]| both)
    }

    #[inline]
    fn add_block(&self, block: &[u64; LEAF], room: &mut Range<u32>, recent: &mut RecentBlocks) -> Result<u32, Need> {
        if block[0] | block[1] | block[2] | block[3] == 0 {
            return Ok(ZERO_BLOCK);
        }
        let h = hash_block(block);
        recent.or_add(*block, h, || {
            let idx = Self::add_small(&self.blocks, self.spill.as_ref(), &self.block_table, self.exact, *block, h, room, Need::Block)?;
            Ok(idx + 1)
        })
    }

    #[inline]
    fn add_node(&self, node: [u64; NODE], room: &mut Range<u32>, recent: &mut RecentNodes) -> Result<u32, Need> {
        let h = hash_block(&node);
        recent.or_add(node, h, || Self::add_small(&self.nodes, self.spill.as_ref(), &self.node_table, self.exact, kept_node(node), h, room, Need::Node))
    }

    #[inline]
    fn add_pair(&self, pair: [u64; 1], room: &mut Range<u32>) -> Result<u32, Need> {
        Self::add_small(&self.pairs, self.spill.as_ref(), &self.pair_table, self.exact, kept_pair(pair), hash_block(&pair), room, Need::Pair)
    }

    /// Adds non-zero words (at least one word non-zero, as the table grows from all live entries).
    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn add_small<const N: usize>(
        chunks: &Chunks,
        spill: Option<&TreeSpill>,
        table: &Slim,
        exact: bool,
        words: [u64; N],
        hash: u64,
        room: &mut Range<u32>,
        need: Need,
    ) -> Result<u32, Need> {
        if !exact && table.shards.is_empty() {
            let number = next_of(room, chunks, N).ok_or(need)?;
            chunks.set(number as usize * N, &words);
            room.start += 1;
            return Ok(number);
        }
        let mut set = None;
        let next = || {
            let number = next_of(room, chunks, N).filter(|&number| table.holds(number))?;
            chunks.set(number as usize * N, &words);
            set = Some(number);
            set
        };
        let (number, new) = table.find_or_add(hash, |n| chunks.get::<N>(n as usize * N, spill) == Some(words), next, need)?;
        if new {
            room.start += 1;
        } else if let Some(unused) = set {
            // Another thread added the same first. These words must not look like a second one.
            chunks.set(unused as usize * N, &[0; N]);
        }
        Ok(number)
    }

    fn ensure_chunk(&mut self, need: Need) -> bool {
        let (each, limit) = match need {
            Need::Block => (LEAF, NUMBERS as usize - 1),
            Need::Node => (NODE, NUMBERS as usize),
            Need::Pair => (1, NUMBERS as usize),
        };
        let may_take = self.may_take;
        let fits = {
            let chunks = match need {
                Need::Block => &self.blocks,
                Need::Node => &self.nodes,
                Need::Pair => &self.pairs,
            };
            !chunks.is_full() || (chunks.len() + CHUNK) / each <= limit
        };
        if !fits {
            return false;
        }
        let ample = self.has_ample_memory();
        let chunks = match need {
            Need::Block => &mut self.blocks,
            Need::Node => &mut self.nodes,
            Need::Pair => &mut self.pairs,
        };
        if !chunks.is_full() {
            return true;
        }
        if chunks.add_chunk(may_take) {
            // All threads wait for each other when there are more chunks, so a large tree gets some at once.
            let more = if ample { chunks.chunks.len() / 4 } else { 0 };
            for _ in 0..more {
                if (chunks.chunks.len() + 1) * CHUNK / each > limit || !chunks.add_chunk(may_take) {
                    break;
                }
            }
            return true;
        }
        if self.spill.is_none() {
            return false;
        }
        let recycled = {
            let spill = self.spill.as_mut().expect("checked Some above");
            match need {
                Need::Block => self.blocks.spill_and_recycle(spill),
                Need::Node => self.nodes.spill_and_recycle(spill),
                Need::Pair => self.pairs.spill_and_recycle(spill),
            }
        };
        if recycled {
            self.epoch = self.epoch.wrapping_add(1);
            return true;
        }
        if self.spill.as_ref().is_some_and(|s| s.error.is_some()) {
            return false;
        }
        self.reclaim(CHUNK as u64 * 8);
        if self.spill.as_ref().is_some_and(|s| s.error.is_some()) {
            return false;
        }
        let try_grow = |tree: &mut Tree| match need {
            Need::Block => tree.blocks.grow(tree.may_take),
            Need::Node => tree.nodes.grow(tree.may_take),
            Need::Pair => tree.pairs.grow(tree.may_take),
        };
        if try_grow(self) {
            return true;
        }
        if self.exact {
            self.freeze_dedup();
            if try_grow(self) {
                return true;
            }
        }
        self.drop_aux_tables();
        try_grow(self)
    }

    fn ensure_table(&mut self, need: Need) -> bool {
        if !self.exact {
            let (table, most) = match need {
                Need::Block => (&mut self.block_table, self.blocks.chunks.len() * CHUNK / LEAF),
                Need::Node => (&mut self.node_table, self.nodes.chunks.len() * CHUNK / NODE),
                Need::Pair => (&mut self.pair_table, self.pairs.chunks.len() * CHUNK),
            };
            if !table.shards.is_empty() {
                table.clear_and_widen(most);
            }
            return true;
        }
        let grow_once = |tree: &mut Tree| {
            let ample = tree.has_ample_memory();
            let spill = tree.spill.as_ref();
            let may_take = tree.may_take;
            match need {
                Need::Block => Self::grow_small(&tree.blocks, spill, &mut tree.block_table, may_take, ample, |words: [u64; LEAF]| hash_block(&words)),
                Need::Node => Self::grow_small(&tree.nodes, spill, &mut tree.node_table, may_take, ample, |kept| hash_block(&kept_node(kept))),
                Need::Pair => Self::grow_small(&tree.pairs, spill, &mut tree.pair_table, may_take, ample, |kept: [u64; 1]| hash_block(&kept_pair(kept))),
            }
        };
        if grow_once(self) {
            return true;
        }
        if self.spill.is_none() || self.spill.as_ref().is_some_and(|s| s.error.is_some()) {
            return false;
        }
        let needed = match need {
            Need::Block => self.block_table.growth_bytes(),
            Need::Node => self.node_table.growth_bytes(),
            Need::Pair => self.pair_table.growth_bytes(),
        };
        self.reclaim(needed);
        if self.spill.as_ref().is_some_and(|s| s.error.is_some()) {
            return false;
        }
        if grow_once(self) {
            return true;
        }
        self.freeze_dedup();
        let (table, most) = match need {
            Need::Block => (&mut self.block_table, self.blocks.chunks.len() * CHUNK / LEAF),
            Need::Node => (&mut self.node_table, self.nodes.chunks.len() * CHUNK / NODE),
            Need::Pair => (&mut self.pair_table, self.pairs.chunks.len() * CHUNK),
        };
        if !table.shards.is_empty() {
            table.clear_and_widen(most);
        }
        true
    }

    /// Makes room only in the chunk store and table named by `need`.
    fn grow(&mut self, need: Need) -> bool {
        self.ensure_chunk(need) && self.ensure_table(need)
    }

    fn grow_small<const N: usize>(
        chunks: &Chunks,
        spill: Option<&TreeSpill>,
        table: &mut Slim,
        may_take: fn(u64) -> bool,
        ample: bool,
        hash: impl Fn([u64; N]) -> u64 + Sync,
    ) -> bool {
        let most = chunks.chunks.len() * CHUNK / N;
        table.grow(may_take, ample, most, chunks.len() / N, |number| {
            chunks.get::<N>(number as usize * N, spill).filter(|words| words.iter().any(|&w| w != 0)).map(&hash)
        })
    }

    /// Builds leaves and internal nodes of `row` and returns `(root_pair, unchanged_from_old_state)`.
    fn build_pair(&self, row: &[u64], old: Option<&Read>, room: &mut Room) -> Result<(u64, Option<u32>), Need> {
        let Room { blocks, nodes, pairs, numbers, ordered, recent, recent_blocks, recent_nodes, .. } = room;
        numbers.clear();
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
                None => self.add_block(block, blocks, recent_blocks)?,
            });
        }
        let old = old.filter(|old| old.padded.len() == leaves * LEAF);
        if leaves == 1 {
            let unchanged = old.filter(|old| old.numbers[0] == numbers[0]).and_then(|old| old.state);
            return Ok((pair_of(numbers[0], 0, 0), unchanged));
        }
        for (below, width, wide) in levels(leaves) {
            for j in 0..width / wide {
                let at = below + wide * j;
                let children = &numbers[at..at + wide];
                if width == wide {
                    let unchanged = old.filter(|old| old.numbers[at..at + wide] == *children).and_then(|old| old.state);
                    let [first, _] = node_of(children);
                    return Ok((first | height(leaves), unchanged));
                }
                let number = match old.filter(|old| old.numbers[at..at + wide] == *children) {
                    Some(old) => old.numbers[below + width + j],
                    None if wide == 2 => {
                        let [first, _] = node_of(children);
                        recent.or_add(first, || self.add_pair([first], pairs))?
                    }
                    None => self.add_node(node_of(children), nodes, recent_nodes)?,
                };
                numbers.push(number);
            }
        }
        unreachable!("a tree with >= 2 leaves returns at its top pair")
    }

    /// See [`Reading::add`]. The row fits.
    fn add(&self, row: &[u64], old: Option<&Read>, room: &mut Room) -> Result<Added, Need> {
        let (pair, unchanged) = self.build_pair(row, old, room)?;
        if let Some(id) = unchanged {
            return Ok(Added { root: Root::Known(id), known: Some(id), exact: self.exact });
        }
        if !self.exact {
            return Ok(Added { root: Root::Pair(pair), known: None, exact: false });
        }
        match room.recent_roots.find_or(pair, || self.find_pair(pair)) {
            Some(id) => Ok(Added { root: Root::Known(id), known: Some(id), exact: true }),
            None => Ok(Added { root: Root::Pair(pair), known: None, exact: true }),
        }
    }

    /// Reads an admitted state by its sequential ID.
    pub fn read_state(&self, id: u32) -> Option<Read> {
        let mut read = Read::default();
        self.read_state_over(id, &mut read)?;
        Some(read)
    }

    /// Reads an admitted state into `read`, recording `read.state = Some(id)`.
    pub fn read_state_over(&self, id: u32, read: &mut Read) -> Option<()> {
        let pair = self.roots.get(id, self.spill.as_ref())?;
        self.read_pair_over(pair, Some(id), read)
    }

    /// Reads any root (admitted or candidate pair).
    pub fn read_root(&self, root: Root) -> Option<Read> {
        match root {
            Root::Known(id) => self.read_state(id),
            Root::Pair(pair) => {
                let mut read = Read::default();
                self.read_pair_over(pair, None, &mut read)?;
                Some(read)
            }
        }
    }

    fn read_pair_over(&self, pair: u64, state: Option<u32>, read: &mut Read) -> Option<()> {
        let Read { padded, ordered, numbers, state: out_state } = read;
        let h = pair_height(pair);
        let leaves = 1usize << h;
        let top_left = (pair >> 32) as u32 & CHILD_MASK;
        let top_right = pair as u32 & CHILD_MASK;
        numbers.clear();
        numbers.resize(size(leaves), NONE);
        if leaves == 1 {
            numbers[0] = top_left;
        } else {
            let mut plan = [(0usize, 0usize, 0usize); 16];
            let mut depth = 0usize;
            for level in levels(leaves) {
                plan[depth] = level;
                depth += 1;
            }
            for &(below, width_below, wide) in plan[..depth].iter().rev() {
                let width = width_below / wide;
                let top = below + width_below;
                for j in 0..width {
                    if width == 1 {
                        numbers[below] = top_left;
                        numbers[below + 1] = top_right;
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
        }
        padded.clear();
        for &number in &numbers[..leaves] {
            padded.extend(self.block(number)?);
        }
        ordered.clear();
        if !self.order.is_as_it_is() {
            std::mem::swap(padded, ordered);
            self.order.back(ordered, padded);
        }
        *out_state = state;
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

    fn add_and_admit(tree: &Shared, row: &[u64], id: u32) -> Added {
        let added = add(tree, row);
        if added.known.is_none() {
            assert!(tree.admit_root(id, added.root));
        }
        added
    }

    #[test]
    fn rows_of_all_widths_share_a_tree_and_each_has_its_own_state() {
        for least in [1, 3, 4, 20, 70] {
            let tree = shared(least, |_| true);
            let rows: Vec<Vec<u64>> = (0..600).map(|k| (0..k as u64 % 150).map(|j| if j * 7 % 11 < k as u64 / 150 { j % 3 } else { 0 }).collect()).collect();
            let mut names: Vec<Vec<u64>> = Vec::new();
            for r in &rows {
                let scratch = add(&tree, r);
                assert_eq!(tree.read().read_root(scratch.root).unwrap().words(), r);
                for (id, before) in names.iter().enumerate().rev().step_by(37).take(6) {
                    let read = tree.read().read_state(id as u32).unwrap();
                    assert_eq!((read.words(), read.prints()), (&before[..], prints(before)));
                    let step = tree.reading(&mut Room::default()).add(r, Some(&read)).unwrap();
                    assert_eq!(step.known, scratch.known);
                    if step.known.is_none() {
                        assert_eq!(step.root, scratch.root);
                    }
                }
                let had = names.iter().position(|kept| kept == r);
                assert_eq!(had, scratch.known.map(|id| id as usize));
                assert_eq!(had, tree.read().find_root(scratch.root).map(|id| id as usize));
                if had.is_none() {
                    assert!(tree.admit_root(names.len() as u32, scratch.root));
                    names.push(r.clone());
                }
            }
            assert_eq!(tree.read().root_count(), names.len());
            for (id, r) in names.iter().enumerate() {
                assert_eq!(tree.read().read_state(id as u32).unwrap().words(), r);
            }
        }
    }

    #[test]
    fn zero_blocks_and_leading_zero_blocks_survive_rehashing() {
        let tree = shared(10, |_| true);
        let mut rows = vec![vec![0u64; 10]];
        for n in 1..20_000u64 {
            rows.push(vec![0, 0, 0, 0, n, 0, n.wrapping_mul(3), 0, 0, 0]);
        }
        for (id, r) in rows.iter().enumerate() {
            let added = add(&tree, r);
            assert!(added.known.is_none());
            assert!(tree.admit_root(id as u32, added.root));
        }
        for (id, r) in rows.iter().enumerate() {
            assert_eq!(tree.read().read_state(id as u32).unwrap().words(), r);
            assert_eq!(add(&tree, r).known, Some(id as u32));
        }
    }

    #[test]
    fn root_chunks_seal_cleanly_across_multiple_chunks_and_heights() {
        let tree = shared(1, |_| true);
        let total = ROOT_CHUNK * 2 + 123;
        let row_at = |n: usize| -> Vec<u64> {
            match n % 199 {
                0 => vec![n as u64; 2],
                1 => vec![n as u64; 6],
                2 => vec![n as u64; 20],
                _ => vec![n as u64; 1],
            }
        };
        for id in 0..total {
            let r = row_at(id);
            let added = add(&tree, &r);
            assert!(added.known.is_none(), "duplicate at {id}");
            assert!(tree.admit_root(id as u32, added.root));
        }
        assert_eq!(tree.read().root_count(), total);
        assert_eq!(tree.read().roots.chunks.len(), 2);
        for id in (0..total).step_by(97) {
            let r = row_at(id);
            assert_eq!(tree.read().read_state(id as u32).unwrap().words(), r);
            assert_eq!(add(&tree, &r).known, Some(id as u32));
        }
        let max_row = vec![1; MOST_LEAVES * LEAF - 1];
        let max_root = add(&tree, &max_row).root;
        assert_eq!(tree.read().read_root(max_root).unwrap().words(), max_row);
        assert!(tree.add(&vec![1; MOST_LEAVES * LEAF]).is_none());
    }

    #[test]
    fn equal_rows_have_equal_states_and_read_back() {
        let tree = shared(100, |_| true);
        let rows: Vec<_> = (0..50).map(|seed| row(seed, 100 - (seed as usize % 3))).collect();
        for (id, r) in rows.iter().enumerate() {
            let Added { root, known, .. } = add(&tree, r);
            assert_eq!((known, tree.read().find_root(root)), (None, None));
            assert_eq!(tree.read().read_root(root).unwrap().words(), r);
            assert!(tree.admit_root(id as u32, root));
        }
        for (id, r) in rows.iter().enumerate() {
            let Added { root, known, .. } = add(&tree, r);
            assert_eq!((root, known), (Root::Known(id as u32), Some(id as u32)));
            assert_eq!(tree.read().read_state(id as u32).unwrap().words(), r);
        }
    }

    #[test]
    fn a_step_from_a_kept_state_has_the_root_of_the_same_row_from_scratch() {
        let tree = shared(200, |_| true);
        let first = row(3, 200);
        let added = add_and_admit(&tree, &first, 0);
        assert_eq!(added.known, None);
        let read = tree.read().read_state(0).unwrap();
        assert_eq!(add(&tree, &first).known, Some(0));
        let same_step = tree.reading(&mut Room::default()).add(&first, Some(&read)).unwrap();
        assert_eq!(same_step.known, Some(0));
        let mut next = first.clone();
        next[17] = 99;
        next[150] = 0;
        next.push(5);
        let step = tree.reading(&mut Room::default()).add(&next, Some(&read)).unwrap();
        let whole = add(&tree, &next);
        assert_eq!(step.root, whole.root);
        assert_eq!(tree.read().read_root(step.root).unwrap().words(), next);
        let mut wide = first.clone();
        wide.extend([7; 40]);
        let wide_root = tree.add(&wide).unwrap();
        assert_eq!(tree.read().read_root(wide_root).unwrap().words(), wide);
    }

    #[test]
    fn a_finished_tree_reads_its_rows_and_adds_none() {
        let tree = shared(10, |_| true);
        let rows: Vec<_> = (0..500).map(|seed| row(seed, 10 + seed as usize % 9)).collect();
        let mut kept = Vec::new();
        for r in &rows {
            if add(&tree, r).known.is_none() {
                add_and_admit(&tree, r, kept.len() as u32);
                kept.push(r);
            }
        }
        tree.finish();
        assert!(kept.iter().enumerate().all(|(id, r)| tree.read().read_state(id as u32).unwrap().words() == *r));
        assert!(tree.add(&rows[0]).is_none());
    }

    #[test]
    fn a_tree_in_a_better_order_has_the_same_rows_with_fewer_nodes() {
        let tree = shared(28, |_| true);
        let row = |a: u64, b: u64| (0..28 + (a + b) % 3).map(|at| if at % 2 == 0 { a * at } else { b + at }).collect::<Vec<u64>>();
        let rows: Vec<_> = (0..200).flat_map(|a| (0..200).map(move |b| row(a, b))).collect();
        for (id, r) in rows.iter().enumerate() {
            add_and_admit(&tree, r, id as u32);
        }
        let order = tree.better_order(rows.len()).expect("400 nodes and not 80,000");
        let new = tree.reordered(order, 3).unwrap();
        let nodes = |tree: &Shared| tree.read().node_table.taken.iter().map(|taken| taken.0.load(Ordering::Relaxed)).sum::<usize>();
        assert!(nodes(&new) < nodes(&tree) / 10, "{} {}", nodes(&new), nodes(&tree));
        for (id, r) in rows.iter().enumerate() {
            let read = new.read().read_state(id as u32).unwrap();
            assert_eq!((read.words(), read.prints()), (&r[..], prints(r)));
            assert_eq!(add(&new, r).known, Some(id as u32));
        }
        let wide: Vec<u64> = (0..90).collect();
        let read = new.read().read_state(7).unwrap();
        for next in [&rows[8], &rows[4000], &wide, &vec![], &vec![0; 31], &vec![0; 32]] {
            let step = new.reading(&mut Room::default()).add(next, Some(&read)).unwrap();
            let whole = add(&new, next);
            assert_eq!((step.root, step.known), (whole.root, whole.known));
            let back = new.read().read_root(step.root).unwrap();
            assert_eq!((back.words(), back.prints()), (&next[..], prints(next)));
            let from_wide = new.reading(&mut Room::default()).add(&rows[8], Some(&back)).unwrap();
            assert_eq!(from_wide.known, Some(8));
        }
    }

    #[test]
    fn a_short_row_is_split_by_its_bytes() {
        let tree = shared(3, |_| true);
        let rows: Vec<Vec<u64>> = (0..40_000u64).map(|n| vec![(n % 200) | ((n / 200) << 8), n % 200, 5]).collect();
        for (id, r) in rows.iter().enumerate() {
            add_and_admit(&tree, r, id as u32);
        }
        let order = tree.better_order(rows.len()).expect("400 leaves and not 40,000");
        let new = tree.reordered(order, 2).unwrap();
        let leaves = |tree: &Shared| tree.read().block_table.taken.iter().map(|taken| taken.0.load(Ordering::Relaxed)).sum::<usize>();
        assert!(leaves(&tree) == 40_000 && leaves(&new) <= 1_000, "{}", leaves(&new));
        for (id, r) in rows.iter().enumerate() {
            assert_eq!(new.read().read_state(id as u32).unwrap().words(), r);
        }
        let wide: Vec<u64> = (0..50).collect();
        let wide_root = add(&new, &wide).root;
        let back = new.read().read_root(wide_root).unwrap();
        assert_eq!((back.words(), back.prints()), (&wide[..], prints(&wide)));
        assert_eq!(new.reading(&mut Room::default()).add(&rows[9], Some(&back)).unwrap().known, Some(9));
    }

    #[test]
    fn a_few_wide_rows_do_not_make_all_trees_taller() {
        let tree = shared(12, |_| true);
        let number = |n: u64, leaf: u64| mix(n * 4 + leaf) % 1000;
        let rows = (0..10_000u64).map(|n| (0..if n % 100 == 0 { 20 } else { 12 }).map(|at| number(n, (at + 1) / 4)).collect::<Vec<u64>>());
        for (id, r) in rows.enumerate() {
            add_and_admit(&tree, &r, id as u32);
        }
        assert!(tree.better_order(10_000).is_none());
    }

    #[test]
    fn budget_exhaustion_leaves_roots_and_table_consistent() {
        static LEFT: AtomicUsize = AtomicUsize::new(0);
        let may_take = |_| {
            let left = LEFT.load(Ordering::Relaxed);
            LEFT.store(left.saturating_sub(1), Ordering::Relaxed);
            left > 0
        };
        for width in [2, 5, 12] {
            let mut rejected = 0;
            for left in 0..40 {
                LEFT.store(left, Ordering::Relaxed);
                let tree = shared(width, may_take);
                let mut admitted = 0u32;
                for n in 0..3_000u64 {
                    let Some(root) = tree.add(&vec![n; width]) else {
                        rejected += 1;
                        break;
                    };
                    if tree.admit_root(admitted, root) {
                        assert_eq!(tree.read().read_state(admitted).unwrap().words(), vec![n; width]);
                        assert_eq!(tree.read().find_root(root), Some(admitted));
                        admitted += 1;
                    } else {
                        rejected += 1;
                        break;
                    }
                }
                assert_eq!(tree.read().root_count(), admitted as usize);
            }
            assert!(rejected > 0, "no budget ran out for width {width}");
        }
    }

    #[test]
    fn concurrent_worker_lookups_see_admitted_roots_across_seals_and_growth() {
        let tree = shared(14, |_| true);
        let total = ROOT_CHUNK * 2 + 5_000;
        let row = |n: u64| (0..14u64).map(|at| if at < 3 { n % 600 } else if at >= 11 { n / 600 } else { 0 }).collect::<Vec<u64>>();
        let done = AtomicBool::new(false);
        std::thread::scope(|scope| {
            let writer = scope.spawn(|| {
                let mut room = Room::default();
                for id in 0..total {
                    let added = tree.reading(&mut room).add(&row(id as u64), None).unwrap();
                    assert!(tree.admit_root(id as u32, added.root));
                }
                done.store(true, Ordering::Release);
            });
            let readers: Vec<_> = (0..3)
                .map(|t| {
                    let tree = &tree;
                    let done = &done;
                    scope.spawn(move || {
                        let mut room = Room::default();
                        let mut n = t as u64;
                        while !done.load(Ordering::Acquire) {
                            let r = row(n % total as u64);
                            let added = tree.reading(&mut room).add(&r, None).unwrap();
                            if let Some(id) = added.known {
                                assert_eq!(id as u64, n % total as u64);
                                assert_eq!(tree.read().read_state(id).unwrap().words(), r);
                            }
                            n += 3;
                        }
                    })
                })
                .collect();
            writer.join().unwrap();
            for r in readers {
                r.join().unwrap();
            }
        });
        assert_eq!(tree.read().root_count(), total);
        for id in (0..total).step_by(997) {
            let r = row(id as u64);
            assert_eq!(tree.read().read_state(id as u32).unwrap().words(), r);
            assert_eq!(add(&tree, &r).known, Some(id as u32));
        }
    }

    #[test]
    fn tables_that_grow_while_threads_add_the_same_rows_number_each_once() {
        for width in [6, 30, 14] {
            let tree = shared(width, |_| true);
            let row = |n: u64| (0..width as u64).map(|at| if at < 3 { n % 600 } else if at + 3 >= width as u64 { n / 600 } else { 0 }).collect::<Vec<u64>>();
            let pairs: Vec<Vec<Root>> = std::thread::scope(|scope| {
                let add_all = |turn: u64| {
                    let (mut room, row, tree) = (Room::default(), &row, &tree);
                    move || {
                        let order = |n: u64| if turn.is_multiple_of(2) { n } else { 299_999 - n };
                        let mut out = vec![Root::Known(0); 300_000];
                        for n in 0..300_000 {
                            out[order(n) as usize] = tree.reading(&mut room).add(&row(order(n)), None).unwrap().root;
                        }
                        out
                    }
                };
                let threads: Vec<_> = (0..4).map(|turn| scope.spawn(add_all(turn))).collect();
                threads.into_iter().map(|thread| thread.join().unwrap()).collect()
            });
            assert!(pairs.iter().all(|of_one| *of_one == pairs[0]), "{width}");
            let distinct: HashSet<u64> = pairs[0].iter().map(|r| match *r { Root::Pair(p) => p, Root::Known(_) => panic!("none admitted yet") }).collect();
            assert_eq!(distinct.len(), 300_000);
            let tree_r = tree.read();
            let top = &tree_r.pair_table;
            let taken: usize = top.taken.iter().map(|taken| taken.0.load(Ordering::Relaxed)).sum();
            let slots = top.shards.iter().flatten().filter(|slot| slot.load(Ordering::Relaxed) != 0).count();
            let expected = if width == 14 { 1_100 } else { 0 };
            assert_eq!((taken, slots), (expected, expected), "{width}");
            assert!((0..300_000).step_by(997).all(|n| tree_r.read_root(pairs[0][n]).unwrap().words() == row(n as u64)));
        }
    }

    #[test]
    fn numbers_get_more_bits_even_when_there_is_no_room_for_more_slots() {
        let mut table = Slim::new();
        assert!(table.grow(|_| true, true, 1000, 0, |_| None));
        let hash = |number: u32| mix(u64::from(number) + 1);
        let most = 1 << table.bits;
        let add = |table: &Slim, number: u32| table.find_or_add(hash(number), |n| n == number, || Some(number), Need::Pair).unwrap();
        (0..1_000).for_each(|number| assert_eq!(add(&table, number), (number, true)));
        assert!(table.holds(most - 2) && !table.holds(most - 1));
        assert!(table.grow(|_| false, false, most as usize, 1_000, |number| Some(hash(number))));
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
        let roots: Vec<Vec<Root>> = std::thread::scope(|scope| {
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
            assert_eq!(tree.read().read_root(root).unwrap().words(), r);
        }
        let (mut distinct, mut found) = (rows.clone(), roots[0].iter().map(|r| match *r { Root::Pair(p) => p, Root::Known(id) => u64::from(id) }).collect::<Vec<_>>());
        distinct.sort();
        distinct.dedup();
        found.sort();
        found.dedup();
        assert_eq!(distinct.len(), found.len());
    }

    #[test]
    fn a_tree_spills_cold_chunks_to_disk_and_reads_every_state_back() {
        static TAKEN: AtomicU64 = AtomicU64::new(0);
        const CAP: u64 = 1024 * 1024;
        fn take(more: u64) -> bool {
            let cur = TAKEN.load(Ordering::Relaxed);
            if cur.saturating_add(more) > CAP {
                return false;
            }
            TAKEN.store(cur + more, Ordering::Relaxed);
            true
        }
        fn give_back(less: u64) {
            let mut cur = TAKEN.load(Ordering::Relaxed);
            loop {
                let next = cur.saturating_sub(less);
                match TAKEN.compare_exchange_weak(cur, next, Ordering::Relaxed, Ordering::Relaxed) {
                    Ok(_) => break,
                    Err(now) => cur = now,
                }
            }
        }
        TAKEN.store(0, Ordering::Relaxed);
        let budget = Arc::new(SpillBudget::new(std::env::temp_dir(), 64 * 1024 * 1024, 1 << 20));
        let tree = Shared::new(Tree::with_spill(14, take, give_back, Arc::clone(&budget)));
        let total = 30_000usize;
        let row_at = |n: usize| -> Vec<u64> {
            let n = n as u64;
            vec![n, n.wrapping_mul(3), n.wrapping_mul(7), n ^ 0x55, n + 11, n + 19, n + 23, n + 29, n + 31, n + 37, n + 41, n + 43, n + 47, n + 53]
        };
        let mut room = Room::default();
        for id in 0..total {
            let r = row_at(id);
            let added = tree.reading(&mut room).add(&r, None).unwrap_or_else(|| {
                let t = tree.read();
                panic!(
                    "id={id} taken={} exact={} spill_bytes={} spill_err={:?} blocks={} nodes={} pairs={} roots={}",
                    TAKEN.load(Ordering::Relaxed),
                    t.is_exact(),
                    t.spill_bytes(),
                    t.spill_error(),
                    t.blocks.bytes() + t.block_table.bytes(),
                    t.nodes.bytes() + t.node_table.bytes(),
                    t.pairs.bytes() + t.pair_table.bytes(),
                    t.roots.bytes() + t.root_table.bytes(),
                );
            });
            assert!(tree.admit_root(id as u32, added.root), "admit {id}");
        }
        assert!(TAKEN.load(Ordering::Relaxed) <= CAP);
        assert!(tree.read().has_spilled(), "expected chunks spilled to disk");
        assert!(tree.read().spill_bytes() > 0);
        assert_eq!(tree.read().root_count(), total);
        std::thread::scope(|scope| {
            let handles: Vec<_> = (0..4)
                .map(|t| {
                    let tree = &tree;
                    scope.spawn(move || {
                        for id in (t..total).step_by(4 * 13) {
                            let got = tree.read().read_state(id as u32).unwrap();
                            assert_eq!(got.words(), row_at(id));
                        }
                    })
                })
                .collect();
            for h in handles {
                h.join().unwrap();
            }
        });
        drop(tree);
        assert_eq!(budget.tree_bytes(), 0);
    }

    #[test]
    fn a_spilled_tree_falls_back_from_exact_tables_without_dropping_rows() {
        static TAKEN: AtomicU64 = AtomicU64::new(0);
        const CAP: u64 = 384 * 1024;
        fn take(more: u64) -> bool {
            let cur = TAKEN.load(Ordering::Relaxed);
            if cur.saturating_add(more) > CAP {
                return false;
            }
            TAKEN.store(cur + more, Ordering::Relaxed);
            true
        }
        fn give_back(less: u64) {
            let mut cur = TAKEN.load(Ordering::Relaxed);
            loop {
                let next = cur.saturating_sub(less);
                match TAKEN.compare_exchange_weak(cur, next, Ordering::Relaxed, Ordering::Relaxed) {
                    Ok(_) => break,
                    Err(now) => cur = now,
                }
            }
        }
        TAKEN.store(0, Ordering::Relaxed);
        let budget = Arc::new(SpillBudget::new(std::env::temp_dir(), 64 * 1024 * 1024, 1 << 20));
        let tree = Shared::new(Tree::with_spill(4, take, give_back, Arc::clone(&budget)));
        let total = 25_000usize;
        let row_at = |n: usize| -> Vec<u64> { vec![n as u64, (n as u64).wrapping_mul(17), n as u64 ^ 0xa5, (n as u64) + 3] };
        let mut saw_non_exact = false;
        let mut room = Room::default();
        for id in 0..total {
            let added = tree.reading(&mut room).add(&row_at(id), None).expect("row keeps fitting");
            saw_non_exact |= !added.exact;
            assert!(tree.admit_root(id as u32, added.root), "admit {id}");
        }
        assert!(saw_non_exact && !tree.read().is_exact());
        assert_eq!(tree.read().root_count(), total);
        let dup = tree.reading(&mut Room::default()).add(&row_at(123), None).unwrap();
        let other = tree.reading(&mut Room::default()).add(&row_at(456), None).unwrap();
        assert!(tree.read().matches_state(123, dup.root));
        assert!(!tree.read().matches_state(123, other.root));
        assert_eq!(tree.read().read_state(123).unwrap().words(), row_at(123));
        assert_eq!(tree.read().read_state((total - 1) as u32).unwrap().words(), row_at(total - 1));
    }

    #[test]
    fn a_spilled_tree_respects_disk_limit() {
        static TAKEN: AtomicU64 = AtomicU64::new(0);
        const CAP: u64 = 512 * 1024;
        fn take(more: u64) -> bool {
            let cur = TAKEN.load(Ordering::Relaxed);
            if cur.saturating_add(more) > CAP {
                return false;
            }
            TAKEN.store(cur + more, Ordering::Relaxed);
            true
        }
        fn give_back(less: u64) {
            let mut cur = TAKEN.load(Ordering::Relaxed);
            loop {
                let next = cur.saturating_sub(less);
                match TAKEN.compare_exchange_weak(cur, next, Ordering::Relaxed, Ordering::Relaxed) {
                    Ok(_) => break,
                    Err(now) => cur = now,
                }
            }
        }
        TAKEN.store(0, Ordering::Relaxed);
        let budget = Arc::new(SpillBudget::new(std::env::temp_dir(), 256 * 1024, 1 << 20));
        let tree = Shared::new(Tree::with_spill(4, take, give_back, Arc::clone(&budget)));
        let mut err = None;
        let mut room = Room::default();
        for id in 0..40_000usize {
            let r = vec![id as u64, (id as u64).wrapping_mul(31), (id as u64) ^ 0x99, (id as u64) + 5];
            let added = tree.reading(&mut room).add(&r, None);
            match added {
                Some(added) if tree.admit_root(id as u32, added.root) => {}
                _ => {
                    err = tree.read().spill_error();
                    break;
                }
            }
        }
        let msg = err.expect("expected disk limit error");
        assert!(msg.contains("DANGER_STATE_DISK_MB"), "{msg}");
    }
}
