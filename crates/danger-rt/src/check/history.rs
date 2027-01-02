//! A breadth-first discovery log. State numbers double as queue positions.
//! The hash table stores the head of each bucket. Each record links only
//! to older records, so spilled blocks never need to be rewritten.
//! Matching a hash *always* requires an equality check by the caller.

use super::bits::Near;
use super::{memory, ROOT};
use std::cell::Cell;
use std::fs::{File, OpenOptions};
use std::io::{self, BufWriter, Seek, SeekFrom, Write};
use std::mem::size_of;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

const MIB: usize = 1 << 20;
const RECORD_BYTES: usize = 41;
/// Past about 130M states a chain is still below eight links on average with this many.
const MOST_HEADS: usize = 1 << 24;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Record {
    pub hash: u64,
    /// A differently seeded second fingerprint. `find` compares it before the exact
    /// equality callback, so a chain candidate is rejected without materializing the
    /// visited state; only a collision on both fingerprints falls back to replay.
    pub hash2: u64,
    link: usize,
    pub parent: usize,
    pub choice: usize,
    pub pid: u8,
}

impl Record {
    fn encode(self) -> [u8; RECORD_BYTES] {
        let mut bytes = [0u8; RECORD_BYTES];
        for (slot, word) in bytes.as_chunks_mut::<8>().0.iter_mut().zip([
            self.hash, self.hash2, self.link as u64, self.parent as u64, self.choice as u64,
        ]) {
            slot.copy_from_slice(&word.to_le_bytes());
        }
        bytes[40] = self.pid;
        bytes
    }

    fn decode(bytes: &[u8; RECORD_BYTES]) -> Self {
        let word = |at| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
        Self {
            hash: word(0), hash2: word(8), link: word(16) as usize, parent: word(24) as usize,
            choice: word(32) as usize, pid: bytes[40],
        }
    }
}

// The three bits for every fingerprint in this bucket stay set until
// rehashing. A missing bit rules out the entire chain without touching
// a single cold page. A positive test is only a hint to follow the links.
#[derive(Clone, Copy)]
struct Bucket {
    head: usize,
    bits: u64,
}

impl Bucket {
    const EMPTY: Self = Self { head: ROOT, bits: 0 };

    #[inline]
    fn mask(hash: u64) -> u64 {
        (1 << (hash >> 58)) | (1 << ((hash >> 52) & 63)) | (1 << ((hash >> 46) & 63))
    }

    #[inline]
    fn prepend(&mut self, hash: u64, id: usize) -> usize {
        self.bits |= Self::mask(hash);
        std::mem::replace(&mut self.head, id)
    }
}

// A disposable copy of packed rows that no longer fit in the FIFO. Each
// row holds exactly the same immutable component IDs as its in-memory copy.
// A short read or lack of space turns a lookup into a replay, never a hit.
struct SnapshotFile {
    file: File,
    start: usize,
    end: usize,
    width: usize,
    bytes: u64,
}

impl SnapshotFile {
    fn read(&self, id: usize) -> Option<Vec<u16>> {
        if !(self.start..self.end).contains(&id) {
            return None;
        }
        let width = self.width.checked_mul(size_of::<u16>())?;
        let offset = ((id - self.start) as u64).checked_mul(width as u64)?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(width).ok()?;
        bytes.resize(width, 0);
        read_at(&self.file, &mut bytes, offset).ok()?;
        let mut words = Vec::new();
        words.try_reserve_exact(self.width).ok()?;
        words.extend(bytes.as_chunks::<2>().0.iter().copied().map(u16::from_le_bytes));
        Some(words)
    }
}

pub(super) fn read_at(file: &File, bytes: &mut [u8], offset: u64) -> io::Result<()> {
    #[cfg(unix)]
    std::os::unix::fs::FileExt::read_exact_at(file, bytes, offset)?;
    #[cfg(not(unix))]
    {
        let mut reader = file;
        reader.seek(SeekFrom::Start(offset))?;
        std::io::Read::read_exact(&mut reader, bytes)?;
    }
    Ok(())
}

pub(super) struct History {
    heads: Vec<Bucket>,
    // [0, spilled) on disk, then two adjacent blocks. Only the last
    // block is growing. Read paths into the previous block stay hot.
    spilled: usize,
    previous: Vec<Record>,
    current: Vec<Record>,
    block: usize,
    buckets: usize,
    snapshot_bytes: usize,
    /// Asked before the records in memory double. A search with a budget of its own never grows.
    may_take: fn(u64) -> bool,
    /// The time spent on reading states back from disk.
    reading: Cell<Duration>,
    disk: Option<File>,
    graph_bytes: u64,
    rows: Option<SnapshotFile>,
    rows_disabled: bool,
    directory: PathBuf,
    reserve: u64,
    budget: Arc<SpillBudget>,
    /// The records of a search that finds its states by their trees, see `History::lean`.
    lean: Option<Slims>,
}

/// Shared disk-usage accounting across the discovery log, liveness edge graph, and spilled tree.
pub(super) struct SpillBudget {
    dir: PathBuf,
    /// The cap on what the search may spill: `DANGER_STATE_DISK_MB`, or, with none, a share of the
    /// disk free in `dir` measured once, before the first byte goes to disk.
    limit: OnceLock<u64>,
    defaulted: bool,
    /// How many searches share the cap, each taking an equal part: the shards of `--shards N`, which
    /// spill to one disk. 1 for a search alone.
    shards: u64,
    reserve: u64,
    tree_bytes: AtomicU64,
    other_bytes: AtomicU64,
}

impl SpillBudget {
    #[cfg(test)]
    pub(super) fn new(dir: PathBuf, limit: u64, reserve: u64) -> Self {
        Self::part_of(dir, limit, 1, reserve)
    }

    /// A budget that is this search's part of `limit`, which `shards` searches share.
    fn part_of(dir: PathBuf, limit: u64, shards: u64, reserve: u64) -> Self {
        SpillBudget { dir, limit: OnceLock::from(limit / shards), defaulted: false, shards, reserve, tree_bytes: AtomicU64::new(0), other_bytes: AtomicU64::new(0) }
    }

    /// A budget whose cap is `1 / DEFAULT_DISK_SHARE` of the disk free in `dir` when it is first asked.
    /// The search has spilled nothing before then, so that is the free disk at its start; a run
    /// that never spills never measures.
    /// With `shards` searches on the disk, each takes an equal part of that share. One measures
    /// the disk after another has begun to spill, so the parts add up to no more than the share of
    /// the disk free when the first began.
    fn share_of_free(dir: PathBuf, reserve: u64, shards: u64) -> Self {
        SpillBudget { dir, limit: OnceLock::new(), defaulted: true, shards, reserve, tree_bytes: AtomicU64::new(0), other_bytes: AtomicU64::new(0) }
    }

    pub(super) fn limit(&self) -> u64 {
        *self.limit.get_or_init(|| available(&self.dir).map_or(u64::MAX, |free| (free / DEFAULT_DISK_SHARE / self.shards).max(MIB as u64)))
    }

    /// Why a spill past the cap stops the search, naming the cap and where it came from.
    pub(super) fn cap_error(&self) -> io::Error {
        let mib = self.limit() / MIB as u64;
        let mut whence = if self.defaulted {
            format!("by default an eighth of the disk free in {} when the search began", self.dir.display())
        } else {
            "as DANGER_STATE_DISK_MB sets".to_owned()
        };
        if self.shards > 1 {
            whence.push_str(&format!(", split among the {} shards of the search", self.shards));
        }
        io::Error::other(format!("{SPILL_CAP}: the search spilled its cap of {mib} MiB to disk, {whence}"))
    }

    /// The bytes on disk now: the discovery log, the liveness edges and the spilled tree.
    pub(super) fn spilled(&self) -> u64 {
        self.tree_bytes().saturating_add(self.other_bytes.load(Ordering::Relaxed))
    }

    pub(super) fn dir(&self) -> &Path {
        &self.dir
    }

    pub(super) fn tree_bytes(&self) -> u64 {
        self.tree_bytes.load(Ordering::Relaxed)
    }

    pub(super) fn set_other(&self, bytes: u64) {
        self.other_bytes.store(bytes, Ordering::Relaxed);
    }

    pub(super) fn reserve_tree(&self, bytes: u64) -> io::Result<()> {
        let _ = self
            .tree_bytes
            .load(Ordering::Relaxed)
            .checked_add(self.other_bytes.load(Ordering::Relaxed))
            .and_then(|n| n.checked_add(bytes))
            .filter(|&n| n <= self.limit())
            .ok_or_else(|| self.cap_error())?;
        check_space(&self.dir, bytes, self.reserve)?;
        self.tree_bytes.fetch_add(bytes, Ordering::Relaxed);
        Ok(())
    }

    pub(super) fn release_tree(&self, bytes: u64) {
        let mut cur = self.tree_bytes.load(Ordering::Relaxed);
        loop {
            let next = cur.saturating_sub(bytes);
            match self.tree_bytes.compare_exchange_weak(cur, next, Ordering::Relaxed, Ordering::Relaxed) {
                Ok(_) => break,
                Err(now) => cur = now,
            }
        }
    }
}

/// A record without fingerprints or a link: the process in the top byte of the parent's number,
/// and the choice.
#[derive(Clone, Copy)]
struct Slim {
    parent: u64,
    choice: u64,
}

/// How many slim records a chunk holds. Chunks never move, so the log never needs twice its size
/// to grow.
const SLIM_CHUNK: usize = 1 << 14;
const SLIM_PARENT: u64 = (1 << 56) - 1;

/// The records of a full chunk. States are found in the order of the states they are found from, so the
/// parents are close to each other, and there are few processes and choices.
struct Packed {
    parents: Near,
    pids: Near,
    choices: Near,
}

impl Packed {
    fn of(chunk: &[Slim]) -> io::Result<Self> {
        Ok(Packed {
            parents: Near::of(chunk.iter().map(|slim| slim.parent & SLIM_PARENT))?,
            pids: Near::of(chunk.iter().map(|slim| slim.parent >> 56))?,
            choices: Near::of(chunk.iter().map(|slim| slim.choice))?,
        })
    }

    fn get(&self, i: usize) -> Slim {
        Slim { parent: self.parents.get(i) | self.pids.get(i) << 56, choice: self.choices.get(i) }
    }

    fn bytes(&self) -> usize {
        size_of::<Self>() + self.parents.bytes() + self.pids.bytes() + self.choices.bytes()
    }
}

#[derive(Default)]
struct Slims {
    /// Every full chunk, and the one that is written.
    chunks: Vec<Packed>,
    last: Vec<Slim>,
    bytes: usize,
}

impl Slim {
    fn record(self) -> Record {
        let parent = self.parent & SLIM_PARENT;
        let parent = if parent == SLIM_PARENT { ROOT } else { parent as usize };
        Record { hash: 0, hash2: 0, link: ROOT, parent, choice: self.choice as usize, pid: (self.parent >> 56) as u8 }
    }
}

impl Slims {
    fn len(&self) -> usize {
        self.chunks.len() * SLIM_CHUNK + self.last.len()
    }

    fn get(&self, id: usize) -> Record {
        let at = id % SLIM_CHUNK;
        self.chunks.get(id / SLIM_CHUNK).map_or_else(|| self.last[at], |chunk| chunk.get(at)).record()
    }

    fn push(&mut self, parent: usize, pid: usize, choice: usize) -> io::Result<()> {
        let parent = if parent == ROOT { SLIM_PARENT } else { parent as u64 };
        if parent > SLIM_PARENT || pid > u8::MAX as usize {
            return Err(io::Error::other("state IDs no longer fit a slim record"));
        }
        self.last.try_reserve(1).map_err(io::Error::other)?;
        self.last.push(Slim { parent: parent | (pid as u64) << 56, choice: choice as u64 });
        if self.last.len() == SLIM_CHUNK {
            let packed = Packed::of(&self.last)?;
            self.chunks.try_reserve(1).map_err(io::Error::other)?;
            self.bytes += packed.bytes();
            self.chunks.push(packed);
            self.last.clear();
        }
        Ok(())
    }
}

/// What a search may spill with no `DANGER_STATE_DISK_MB`: this fraction of the free disk. Two
/// searches of one downstream model spilled 44 GB in six hours with no cap, into deleted files
/// that `du` does not show.
pub(super) const DEFAULT_DISK_SHARE: u64 = 8;

/// The start of the error a search gets when it spills its cap; `Verdict::SpillCap` is told by it.
pub(crate) const SPILL_CAP: &str = "the state index reached DANGER_STATE_DISK_MB";

/// How many shards of one search, on one machine, share its spill cap. `danger check --shards N` sets it
/// for each of the N.
pub(crate) const SHARDS: &str = "DANGER_STATE_DISK_SHARDS";

/// The free disk a search leaves to everything else on the machine.
const RESERVE: u64 = 4096 * MIB as u64;

fn mib(name: &str, default: u64) -> io::Result<u64> {
    match std::env::var_os(name) {
        None => Ok(default),
        Some(s) => s.to_str().and_then(|s| s.parse::<u64>().ok())
            .and_then(|n| n.checked_mul(MIB as u64))
            .ok_or_else(|| io::Error::other(format!("{name} needs a whole number of MiB"))),
    }
}

/// The capacity split a discovery-log budget buys: bucket heads, the snapshot-cache tier,
/// and the record-log blocks. Pure so the split's shape is unit-testable: heads cap at 2^24
/// (over 130M states at an average chain below eight, past which the budget pays per extra
/// head more than the buckets save in chain reads), snapshots cap at 32 MiB, and the record
/// log takes the remainder rounded down to a power of two.
fn split_budget(bytes: usize) -> (usize, usize, usize, usize) {
    let per_block = 2 * size_of::<Record>();
    let buckets = 1usize << (bytes / 32).ilog2().min(MOST_HEADS.ilog2());
    let cache = (bytes / 3).min(32 * MIB);
    let room = bytes - cache - buckets * size_of::<Bucket>();
    let fit = room / per_block;
    // One block is a power of two not larger than what the room actually
    // holds or than half the heads; the remainder under one block pair is
    // the snapshot tier's share.
    let block = 1usize << fit.max(1).ilog2();
    let block = block.max(1).min(buckets / 2).min(fit.max(1));
    // `snapshot` keeps the production semantics: the snapshot tier is the cache's share plus
    // the slack a block pair leaves, which is what History::new has always set aside.
    let snapshot = bytes - buckets * size_of::<Bucket>() - block * per_block;
    (buckets, cache, block, snapshot)
}

impl History {
    pub fn new() -> io::Result<Self> {
        let bytes = mib("DANGER_STATE_MEMORY_MB", 256 * MIB as u64)?;
        let bytes = usize::try_from(bytes).ok().filter(|n| *n >= MIB)
            .ok_or_else(|| io::Error::other("DANGER_STATE_MEMORY_MB must fit in memory and be at least 1"))?;
        // Small budgets need a larger share of snapshots to keep a whole
        // breadth-first layer hot. Once the cache has 32 MiB, prefer longer
        // in-memory log blocks; the block rounds down to a power of two and
        // leaves space for more snapshots.
        let (buckets, _, block, snapshot) = split_budget(bytes);
        let directory = std::env::var_os("DANGER_STATE_DIR").map(PathBuf::from)
            .unwrap_or_else(std::env::temp_dir);
        // `--shards N` runs N searches that spill to one disk, and they share one cap.
        let shards = match std::env::var(SHARDS) {
            Ok(n) => n.parse::<u64>().ok().filter(|n| *n >= 1).ok_or_else(|| io::Error::other(format!("{SHARDS} needs a whole number of shards, at least 1")))?,
            Err(_) => 1,
        };
        let budget = match std::env::var_os("DANGER_STATE_DISK_MB") {
            Some(_) => SpillBudget::part_of(directory.clone(), mib("DANGER_STATE_DISK_MB", u64::MAX)?, shards, RESERVE),
            None => SpillBudget::share_of_free(directory.clone(), RESERVE, shards),
        };
        let mut history = Self::with_budget(block, directory, budget);
        history.buckets = buckets;
        history.snapshot_bytes = snapshot;
        if std::env::var_os("DANGER_STATE_MEMORY_MB").is_none() {
            history.may_take = memory::has_room_for;
        }
        Ok(history)
    }

    #[cfg(test)]
    pub(super) fn with_settings(block: usize, directory: PathBuf, limit: u64) -> Self {
        Self::with_settings_reserve(block, directory, limit, RESERVE)
    }

    #[cfg(test)]
    fn with_settings_reserve(block: usize, directory: PathBuf, limit: u64, reserve: u64) -> Self {
        Self::with_budget(block, directory.clone(), SpillBudget::new(directory, limit, reserve))
    }

    fn with_budget(block: usize, directory: PathBuf, budget: SpillBudget) -> Self {
        let rows_disabled = budget.limit.get() == Some(&0);
        let reserve = budget.reserve;
        let budget = Arc::new(budget);
        Self {
            heads: vec![Bucket::EMPTY; block.min(1024)],
            previous: Vec::new(), current: Vec::new(), spilled: 0, block, buckets: block * 8, snapshot_bytes: block * 32, may_take: |_| false, reading: Cell::default(),
            disk: None, graph_bytes: 0, rows: None, rows_disabled, directory, reserve, budget,
            lean: None,
        }
    }

    pub(super) fn spill_budget(&self) -> Option<Arc<SpillBudget>> {
        (!self.directory.as_os_str().is_empty()).then(|| Arc::clone(&self.budget))
    }

    #[cfg(test)]
    pub fn with_test_disk(block: usize, limit: u64) -> Self {
        Self::with_settings_reserve(block, std::env::temp_dir(), limit, MIB as u64)
    }

    pub fn snapshot_bytes(&self) -> usize {
        self.snapshot_bytes
    }

    /// The memory that the records in memory and the bucket heads take.
    pub fn bytes(&self) -> usize {
        let slim = self.lean.as_ref().map_or(0, |lean| lean.bytes + lean.last.capacity() * size_of::<Slim>());
        (self.previous.capacity() + self.current.capacity()) * size_of::<Record>() + self.heads.capacity() * size_of::<Bucket>() + slim
    }

    /// Keeps only each record's parent, process and choice, for a search that finds a state by its
    /// tree and not by its fingerprints: a few bytes a state, with no buckets. `find` is then not to be
    /// asked until `fatten` gives the fingerprints back.
    pub fn lean(&mut self) {
        if self.len() == 0 {
            self.lean = Some(Slims::default());
        }
    }

    pub fn is_lean(&self) -> bool {
        self.lean.is_some()
    }

    /// Makes a lean log whole again, with each state's fingerprints from `prints`.
    pub fn fatten(&mut self, mut prints: impl FnMut(usize) -> (u64, u64)) -> io::Result<()> {
        let Some(lean) = self.lean.take() else { return Ok(()) };
        // Consume full chunks in order, freeing each before expanding the
        // next. Only the uncompressed tail has fewer than SLIM_CHUNK records.
        let full = lean.chunks.into_iter().flat_map(|chunk| {
            (0..SLIM_CHUNK).map(move |at| chunk.get(at))
        });
        for (id, slim) in full.chain(lean.last).enumerate() {
            let record = slim.record();
            let (hash, hash2) = prints(id);
            self.push(hash, hash2, record.parent, record.pid as usize, record.choice)?;
        }
        Ok(())
    }

    pub fn len(&self) -> usize {
        match &self.lean {
            Some(lean) => lean.len(),
            None => self.spilled + self.previous.len() + self.current.len(),
        }
    }

    /// The bytes this search keeps on disk (the discovery log, liveness edges, spilled tree and
    /// archived rows), and its cap once it has been measured.
    pub fn disk_bytes(&self) -> (u64, Option<u64>) {
        let rows = self.rows.as_ref().map_or(0, |r| r.bytes);
        (self.budget.spilled().saturating_add(rows), self.budget.limit.get().copied())
    }

    /// How many discovery records live in the state file, not in memory.
    pub fn spilled_records(&self) -> usize {
        self.spilled
    }

    #[inline]
    pub fn record(&self, id: usize) -> io::Result<Record> {
        if let Some(lean) = &self.lean {
            return Ok(lean.get(id));
        }
        if id >= self.spilled {
            let offset = id - self.spilled;
            if offset < self.previous.len() {
                return Ok(self.previous[offset]);
            }
            return Ok(self.current[offset - self.previous.len()]);
        }
        self.read_cold(id)
    }

    pub fn reading(&self) -> Duration {
        self.reading.get()
    }

    fn timed<T>(&self, read: impl FnOnce() -> T) -> T {
        let begun = Instant::now();
        let out = read();
        self.reading.set(self.reading.get() + begun.elapsed());
        out
    }

    #[inline(never)]
    fn read_cold(&self, id: usize) -> io::Result<Record> {
        let file = self.disk.as_ref().expect("spilled states have a backing file");
        let mut bytes = [0u8; RECORD_BYTES];
        let offset = id as u64 * RECORD_BYTES as u64;
        self.timed(|| read_at(file, &mut bytes, offset))?;
        let record = Record::decode(&bytes);
        if (record.link != ROOT && record.link >= id)
            || (id == 0 && record.parent != ROOT)
            || (id > 0 && record.parent >= id)
            || record.pid >= 64
        {
            return Err(io::Error::other("invalid record in the state file"));
        }
        Ok(record)
    }

    #[inline]
    pub fn find(&self, hash: u64, hash2: u64, mut equal: impl FnMut(usize) -> io::Result<bool>) -> io::Result<Option<usize>> {
        assert!(self.lean.is_none(), "a lean discovery log has no fingerprints to find a state by");
        let bucket = self.heads[hash as usize & (self.heads.len() - 1)];
        let required = Bucket::mask(hash);
        if bucket.bits & required != required {
            return Ok(None);
        }
        let mut id = bucket.head;
        while id != ROOT {
            let record = self.record(id)?;
            if record.hash == hash && record.hash2 == hash2 && equal(id)? {
                return Ok(Some(id));
            }
            id = record.link;
        }
        Ok(None)
    }

    fn rehash(&mut self, n: usize) -> io::Result<()> {
        debug_assert_eq!(self.spilled, 0);
        self.heads.try_reserve_exact(n - self.heads.len()).map_err(io::Error::other)?;
        self.heads.fill(Bucket::EMPTY);
        self.heads.resize(n, Bucket::EMPTY);
        for (id, record) in self.previous.iter_mut().chain(&mut self.current).enumerate() {
            let head = &mut self.heads[record.hash as usize & (n - 1)];
            record.link = head.prepend(record.hash, id);
        }
        Ok(())
    }

    /// The process and choice of each step from the initial state to a kept one.
    #[inline(never)]
    pub fn moves(&self, mut at: usize) -> io::Result<Vec<(usize, usize)>> {
        let mut path = Vec::new();
        while at != 0 {
            let record = self.record(at)?;
            path.try_reserve(1).map_err(io::Error::other)?;
            path.push((record.pid as usize, record.choice));
            at = record.parent;
        }
        path.reverse();
        Ok(path)
    }

    pub fn push(&mut self, hash: u64, hash2: u64, parent: usize, pid: usize, choice: usize) -> io::Result<usize> {
        let id = self.len();
        if let Some(lean) = &mut self.lean {
            lean.push(parent, pid, choice)?;
            return Ok(id);
        }
        if id == ROOT {
            return Err(io::Error::other("state IDs no longer fit the host address width"));
        }
        if self.current.len() == self.block {
            if self.previous.is_empty() {
                std::mem::swap(&mut self.current, &mut self.previous);
            } else if !self.grow() {
                self.spill()?;
                std::mem::swap(&mut self.current, &mut self.previous);
            }
        }
        if self.spilled == 0 && id >= self.heads.len() && self.heads.len() < self.buckets.max(MOST_HEADS) {
            self.rehash(self.heads.len() * 2)?;
        }
        self.current.try_reserve(1).map_err(io::Error::other)?;
        let bucket = hash as usize & (self.heads.len() - 1);
        let link = self.heads[bucket].prepend(hash, id);
        self.current.push(Record { hash, hash2, link, parent, pid: pid as u8, choice });
        Ok(id)
    }

    /// Save consecutive rows before their ring slots are overwritten.
    /// Keep a consecutive file so IDs directly index it. Writes stop at
    /// the wrap point of the ring.
    pub fn save_rows(&mut self, start: usize, width: usize, tail: &[u16]) {
        if self.rows_disabled || width == 0 || tail.is_empty() {
            return;
        }
        if self.rows.as_ref().is_some_and(|rows| start < rows.end) {
            return; // already written in a batch
        }
        if self.write_rows(start, width, tail).is_none() {
            self.discard_rows();
        }
    }

    fn write_rows(&mut self, start: usize, width: usize, tail: &[u16]) -> Option<()> {
        let count = (tail.len() / width).min((2 * MIB / width).max(1));
        let end = start.checked_add(count)?;
        let bytes = count.checked_mul(width)?.checked_mul(size_of::<u16>())?;
        let prior = self.rows.as_ref().map_or(0, |r| r.bytes);
        let through = prior.checked_add(bytes as u64)?;
        let log_bytes = (self.spilled as u64).checked_mul(RECORD_BYTES as u64)?;
        if count == 0 || through.checked_add(log_bytes)?.checked_add(self.graph_bytes)?.checked_add(self.budget.tree_bytes())? > self.budget.limit() {
            return None;
        }
        check_space(&self.directory, bytes as u64, self.reserve).ok()?;
        if self.rows.is_none() {
            self.rows = Some(SnapshotFile {
                file: scratch(&self.directory).ok()?, start, end: start, width, bytes: 0,
            });
        }
        let rows = self.rows.as_mut()?;
        if start != rows.end || width != rows.width {
            return None;
        }
        let mut data = Vec::new();
        data.try_reserve_exact(bytes).ok()?;
        for word in &tail[..count * width] {
            data.extend_from_slice(&word.to_le_bytes());
        }
        // On non-Unix hosts reads move the shared file position.
        rows.file.seek(SeekFrom::End(0)).ok()?;
        rows.file.write_all(&data).ok()?;
        rows.end = end;
        rows.bytes = through;
        Some(())
    }

    pub fn discard_rows(&mut self) {
        self.rows = None;
        self.rows_disabled = true;
    }

    pub fn archived_row(&self, id: usize) -> Option<Vec<u16>> {
        let rows = self.rows.as_ref()?;
        self.timed(|| rows.read(id))
    }

    // Discovery records and liveness edges are necessary for a verdict.
    // Archived snapshots can be dropped in favor of deterministic replay.
    fn require_space(&mut self, bytes: u64) -> io::Result<()> {
        let through = (self.spilled as u64).checked_mul(RECORD_BYTES as u64)
            .and_then(|n| n.checked_add(self.graph_bytes))
            .and_then(|n| n.checked_add(self.budget.tree_bytes()))
            .and_then(|n| n.checked_add(bytes))
            .filter(|&n| n <= self.budget.limit())
            .ok_or_else(|| self.budget.cap_error())?;
        if self.rows.as_ref().is_some_and(|r| through > self.budget.limit().saturating_sub(r.bytes)) {
            self.discard_rows();
        }
        if let Err(err) = check_space(&self.directory, bytes, self.reserve) {
            if self.rows.is_none() {
                return Err(err);
            }
            self.discard_rows();
            check_space(&self.directory, bytes, self.reserve)?;
        }
        Ok(())
    }

    pub fn append_graph(&mut self, disk: &mut Option<File>, data: &[u8]) -> io::Result<u64> {
        self.require_space(data.len() as u64)?;
        if disk.is_none() {
            *disk = Some(scratch(&self.directory)?);
            eprintln!("danger: storing liveness edges in a temporary file in {}", self.directory.display());
        }
        let file = disk.as_mut().unwrap();
        let start = self.graph_bytes;
        file.write_all(data)?;
        self.graph_bytes += data.len() as u64;
        self.budget.set_other((self.spilled as u64).saturating_mul(RECORD_BYTES as u64).saturating_add(self.graph_bytes));
        Ok(start)
    }

    /// Doubles the records kept in memory if the machine has room for them: both blocks become the
    /// previous one, so no record moves to another number.
    fn grow(&mut self) -> bool {
        let block = self.block * 2;
        if self.spilled > 0 || !(self.may_take)((block * size_of::<Record>()) as u64) {
            return false;
        }
        let mut next = Vec::new();
        if next.try_reserve_exact(block).is_err() || self.previous.try_reserve_exact(self.current.len()).is_err() {
            return false;
        }
        self.previous.append(&mut self.current);
        self.current = next;
        self.block = block;
        true
    }

    fn spill(&mut self) -> io::Result<()> {
        let bytes = (self.previous.len() as u64).checked_mul(RECORD_BYTES as u64)
            .ok_or_else(|| io::Error::other("state file block too large"))?;
        self.require_space(bytes)?;
        if self.disk.is_none() {
            // One last rehash before the links in old records become immutable.
            self.rehash(self.buckets.max(self.heads.len()))?;
            self.disk = Some(scratch(&self.directory)?);
            eprintln!("danger: storing older states in a temporary file in {}", self.directory.display());
        }
        let file = self.disk.as_mut().unwrap();
        file.seek(SeekFrom::End(0))?;
        let mut writer = BufWriter::with_capacity(64 * 1024, file);
        for record in &self.previous {
            writer.write_all(&record.encode())?;
        }
        writer.flush()?;
        self.spilled += self.previous.len();
        self.budget.set_other((self.spilled as u64).saturating_mul(RECORD_BYTES as u64).saturating_add(self.graph_bytes));
        self.previous.clear();
        Ok(())
    }
}

// Keep the file private and anonymous for the whole search, including
// Ctrl-C and child-process exit. Do not reuse data from an earlier run.
pub(super) fn scratch(dir: &Path) -> io::Result<File> {
    let mut open = OpenOptions::new();
    open.read(true).write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut open, 0o600);
    #[cfg(windows)]
    std::os::windows::fs::OpenOptionsExt::custom_flags(&mut open, 0x04000000); // FILE_FLAG_DELETE_ON_CLOSE
    for i in 0..128 {
        let path = dir.join(format!("danger-states-{}-{i}", std::process::id()));
        match open.open(&path) {
            Ok(file) => {
                #[cfg(not(windows))]
                std::fs::remove_file(&path)?;
                return Ok(file);
            }
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    }
    Err(io::Error::other("cannot create a unique temporary state file"))
}

pub(super) fn check_space(dir: &Path, next: u64, reserve: u64) -> io::Result<()> {
    let free = available(dir).map_err(|e| io::Error::other(format!(
        "cannot check free space in {} ({e})", dir.display()
    )))?;
    if free.saturating_sub(reserve) < next {
        return Err(io::Error::other(format!(
            "insufficient free space in {} to keep 4 GiB in reserve", dir.display()
        )));
    }
    Ok(())
}

#[cfg(not(windows))]
fn available(dir: &Path) -> io::Result<u64> {
    // POSIX format puts available 1K blocks immediately before capacity.
    // Either the filesystem name or the mount point can contain spaces.
    let out = std::process::Command::new("df").env("LC_ALL", "C")
        .args(["-Pk"]).arg(dir.canonicalize()?).output()?;
    if out.status.success() {
        let text = String::from_utf8_lossy(&out.stdout);
        if let Some(row) = text.lines().nth(1) {
            let mut fields = row.split_whitespace();
            let mut previous = "";
            for field in fields.by_ref() {
                if field.ends_with('%') && field.trim_end_matches('%').parse::<u64>().is_ok() {
                    if let Some(bytes) = previous.parse::<u64>().ok().and_then(|k| k.checked_mul(1024)) {
                        return Ok(bytes);
                    }
                    break;
                }
                previous = field;
            }
        }
    }
    Err(io::Error::other("df did not report available space"))
}

#[cfg(windows)]
fn available(dir: &Path) -> io::Result<u64> {
    use std::os::windows::ffi::OsStrExt;
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetDiskFreeSpaceExW(path: *const u16, available: *mut u64, total: *mut u64, free: *mut u64) -> i32;
    }
    let path: Vec<_> = dir.canonicalize()?.as_os_str().encode_wide().chain([0]).collect();
    let mut bytes = 0;
    // SAFETY: path is NUL-terminated, bytes is writable and the two
    // unused optional output pointers may be null.
    if unsafe { GetDiskFreeSpaceExW(path.as_ptr(), &mut bytes, std::ptr::null_mut(), std::ptr::null_mut()) } == 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn full_width_records_round_trip() {
        let r = Record {
            hash: u64::MAX, hash2: u64::MAX - 1, link: usize::MAX - 2, parent: usize::MAX - 3,
            choice: usize::MAX - 4, pid: 63,
        };
        assert_eq!(Record::decode(&r.encode()), r);
    }

    #[test]
    fn budget_split_caps_heads_and_snapshots_and_dumps_the_rest_into_records() {
        let record = size_of::<Record>();
        let head = size_of::<Bucket>();
        // The default 256 MiB budget: 2^23 heads, a 32 MiB snapshot tier, and the record
        // log rounding down to a power of two for whatever remains.
        let (buckets, cache, block, snapshot) = split_budget(256 * MIB);
        assert_eq!(buckets, 1 << 23);
        assert_eq!(cache, 32 * MIB);
        assert_eq!(block, 1 << 20);
        assert_eq!(snapshot, 256 * MIB - buckets * head - block * 2 * record);
        assert!(snapshot >= 32 * MIB, "the snapshot tier still keeps its cache share");

        // A big budget stops buying heads at 2^24 and lets the record log grow.
        let (buckets, cache, block, _) = split_budget(2048 * MIB);
        assert_eq!(buckets, 1 << 24, "the head cap frees the budget for records");
        assert_eq!(cache, 32 * MIB);
        assert_eq!(block, 1 << 23, "two record blocks keep a 13M+-state visited set hot");

        // Every budget splits without overrun; the cache share lives inside the snapshot
        // tier, and heads + blocks + snapshot re-add to the whole.
        for bytes in [MIB, 8 * MIB, 64 * MIB, 256 * MIB, 2048 * MIB, 8192 * MIB] {
            let (buckets, cache, block, snapshot) = split_budget(bytes);
            assert!(buckets <= bytes && cache <= bytes && block >= 1);
            assert!(snapshot >= cache, "{bytes}");
            assert_eq!(buckets * head + block * 2 * record + snapshot, bytes, "{bytes}");
        }
    }

    #[test]
    fn a_lean_log_keeps_the_moves_and_fattens_into_one_that_finds() -> io::Result<()> {
        let hash = |i: usize| (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let n = SLIM_CHUNK + 10;
        // Blocks that hold the whole log once it is fat, as there is no disk to spill to.
        let mut log = History::with_settings(1 << 17, PathBuf::new(), 0);
        log.lean();
        assert!(log.is_lean());
        for i in 0..n {
            assert_eq!(log.push(0, 0, if i == 0 { ROOT } else { i / 2 }, i % 64, i * 3)?, i);
        }
        assert_eq!(log.len(), n);
        let record = log.record(n - 1)?;
        assert_eq!((record.parent, record.pid as usize, record.choice), ((n - 1) / 2, (n - 1) % 64, (n - 1) * 3));
        assert_eq!(log.record(0)?.parent, ROOT);
        let lean = log.moves(n - 1)?;
        assert_eq!(size_of::<Slim>(), 16);
        assert!(log.bytes() <= n.div_ceil(SLIM_CHUNK) * SLIM_CHUNK * 16 + 1024 * size_of::<Bucket>(), "no buckets to grow and no doubling");
        log.fatten(|id| (hash(id), !hash(id)))?;
        assert!(!log.is_lean());
        assert_eq!(log.len(), n);
        assert_eq!(log.moves(n - 1)?, lean);
        for id in [0, 1, SLIM_CHUNK - 1, SLIM_CHUNK, n - 1] {
            assert_eq!(log.find(hash(id), !hash(id), |_| Ok(true))?, Some(id));
        }
        Ok(())
    }

    #[test]
    fn filter_cannot_hide_a_match_across_rehashes() -> io::Result<()> {
        let mut log = History::with_settings(8192, PathBuf::new(), 0);
        for i in 0usize..15_000 {
            let hash = (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            log.push(hash, hash ^ 0x2545_f491_4f6c_dd1d, i.wrapping_sub(1), 0, 0)?;
        }
        for id in 0usize..15_000 {
            let hash = (id as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            assert_eq!(log.find(hash, hash ^ 0x2545_f491_4f6c_dd1d, |_| Ok(true))?, Some(id));
        }
        Ok(())
    }

    #[test]
    fn same_hash_is_never_itself_a_match() -> io::Result<()> {
        let mut log = History::with_settings(8, PathBuf::new(), 0);
        for i in 0usize..16 {
            log.push(1, 1, i.wrapping_sub(1), 1, 0)?;
        }
        assert_eq!(log.find(1, 1, |id| Ok(id == 0))?, Some(0));
        assert_eq!(log.find(1, 1, |_| Ok(false))?, None);
        // a differing second fingerprint rules the candidate out without materializing
        assert_eq!(log.find(1, 2, |id| Ok(id == 0))?, None);
        assert!(log.push(1, 1, 15, 1, 0).is_err());
        assert_eq!(log.len(), 16);
        Ok(())
    }

    /// With no DANGER_STATE_DISK_MB a search may spill an eighth of the disk free when it first
    /// spills, and no more: past that it stops with the error that names the cap.
    #[test]
    fn the_default_spill_cap_is_a_share_of_the_free_disk() -> io::Result<()> {
        let dir = std::env::temp_dir();
        let free = available(&dir)?;
        let mut log = History::with_budget(16, dir.clone(), SpillBudget::share_of_free(dir, MIB as u64, 1));
        assert_eq!(log.disk_bytes(), (0, None), "nothing is measured before the first spill");
        for id in 0usize..200 {
            log.push(id as u64, id as u64, id.wrapping_sub(1), 0, id)?;
        }
        let (spilled, cap) = log.disk_bytes();
        assert!(spilled > 0);
        let cap = cap.expect("measured at the first spill");
        // The disk is shared with other work, so allow it to move by a quarter while we measure.
        let share = free / DEFAULT_DISK_SHARE;
        assert!(cap >= MIB as u64 && cap.abs_diff(share) <= share / 4 + MIB as u64, "{cap} of {free}");
        // A budget whose cap is what has been spilled refuses the next block with the cap's error.
        Arc::get_mut(&mut log.budget).expect("one owner").limit = OnceLock::from(spilled);
        let err = (0..200usize).try_for_each(|id| log.push(1000 + id as u64, id as u64, id, 0, id).map(drop)).unwrap_err();
        let msg = err.to_string();
        assert!(msg.starts_with(SPILL_CAP) && msg.contains("an eighth of the disk free"), "{msg}");
        Ok(())
    }

    /// The shards of `--shards N` spill to one disk, so each takes a part of the one cap: of the
    /// default share, or of DANGER_STATE_DISK_MB, and the cap's error says so.
    #[test]
    fn the_shards_of_a_search_share_one_spill_cap() -> io::Result<()> {
        let dir = std::env::temp_dir();
        let free = available(&dir)?;
        let part = SpillBudget::share_of_free(dir.clone(), MIB as u64, 4).limit();
        let share = free / DEFAULT_DISK_SHARE / 4;
        assert!(part >= MIB as u64 && part.abs_diff(share) <= share / 4 + MIB as u64, "{part} of {free}");
        let set = SpillBudget::part_of(dir, 400 * MIB as u64, 4, MIB as u64);
        assert_eq!(set.limit(), 100 * MIB as u64);
        let msg = set.cap_error().to_string();
        assert!(msg.contains("100 MiB") && msg.contains("as DANGER_STATE_DISK_MB sets, split among the 4 shards"), "{msg}");
        Ok(())
    }

    #[test]
    fn links_reach_every_state_across_spills() -> io::Result<()> {
        let mut log = History::with_test_disk(16, u64::MAX);
        for id in 0usize..135 {
            let key = (id % 9) as u64;
            log.push(key, 0x517c + id as u64, id.wrapping_sub(1), id % 64, id)?;
        }
        assert!(log.spilled >= 96);
        for id in 0usize..135 {
            assert_eq!(log.find((id % 9) as u64, 0x517c + id as u64, |found| Ok(found == id))?, Some(id));
            // a candidate whose second fingerprint differs is rejected without materializing
            assert_eq!(log.find((id % 9) as u64, 0x517c + (id + 1) as u64, |_| Ok(true))?, None);
            let node = log.record(id)?;
            assert_eq!((node.parent, node.choice, node.pid as usize), (id.wrapping_sub(1), id, id % 64));
        }
        log.disk.as_mut().unwrap().set_len(0)?;
        assert!(log.find(0, 0, |id| Ok(id == 0)).is_err());
        Ok(())
    }

    #[test]
    fn records_stay_in_memory_while_there_is_room_and_keep_their_numbers() -> io::Result<()> {
        for (room, spills) in [(0u64, true), (100, true), (u64::MAX, false)] {
            let mut log = History::with_test_disk(16, u64::MAX);
            log.may_take = match room {
                0 => |_| false,
                100 => |bytes| bytes <= (64 * size_of::<Record>()) as u64,
                _ => |_| true,
            };
            for id in 0usize..1000 {
                log.push((id % 9) as u64, id as u64, id.wrapping_sub(1), id % 64, id)?;
            }
            assert_eq!(log.spilled > 0, spills, "{room}");
            assert_eq!(log.len(), 1000);
            for id in 0usize..1000 {
                assert_eq!(log.find((id % 9) as u64, id as u64, |found| Ok(found == id))?, Some(id));
                let node = log.record(id)?;
                assert_eq!((node.parent, node.choice, node.pid as usize), (id.wrapping_sub(1), id, id % 64));
            }
        }
        Ok(())
    }

    #[test]
    fn archived_rows_have_exact_bounds_and_survive_out_of_order_reads() -> io::Result<()> {
        let mut log = History::with_test_disk(4, 64);
        log.save_rows(5, 2, &[0, 1, 2, 3, 4, 5]);
        log.save_rows(6, 2, &[2, 3, 4, 5]);
        assert_eq!(log.archived_row(4), None);
        assert_eq!(log.archived_row(8), None);
        assert_eq!(log.archived_row(7), Some(vec![4, 5]));
        assert_eq!(log.archived_row(5), Some(vec![0, 1]));
        log.save_rows(8, 2, &[u16::MAX, 17]);
        assert_eq!(log.archived_row(6), Some(vec![2, 3]));
        assert_eq!(log.archived_row(8), Some(vec![u16::MAX, 17]));
        log.rows.as_ref().unwrap().file.set_len(15)?;
        assert_eq!(log.archived_row(8), None, "a short read must fall back to replay");
        Ok(())
    }

    #[test]
    fn log_has_priority_under_a_shared_disk_budget() -> io::Result<()> {
        let mut log = History::with_test_disk(4, 4 * RECORD_BYTES as u64);
        log.save_rows(0, 1, &[5, 4, 3, 2]);
        assert_eq!(log.archived_row(0), Some(vec![5]));
        for i in 0usize..9 {
            log.push(0, 0, i.wrapping_sub(1), 0, 0)?;
        }
        assert_eq!(log.archived_row(0), None);
        assert_eq!(log.record(3)?.parent, 2);
        assert_eq!(log.spilled, 4);
        log.save_rows(4, 1, &[1]);
        assert_eq!(log.archived_row(4), None);
        Ok(())
    }

    #[test]
    fn optional_cache_failures_keep_the_log_available() -> io::Result<()> {
        let mut log = History::with_test_disk(4, 7);
        log.save_rows(10, 2, &[1, 0, 1, 0]);
        assert!(log.rows_disabled);
        assert_eq!(log.archived_row(10), None);
        assert_eq!(log.push(4, 0, ROOT, 0, 0)?, 0);
        Ok(())
    }
}
