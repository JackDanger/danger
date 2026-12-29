//! Every state kept, as a tree of shared blocks (the collapse compression of SPIN and LTSmin).
//!
//! A row of words is cut into blocks of [`LEAF`] words, and the blocks are the leaves of a tree. Each
//! distinct block is kept once, and so is each distinct node, which is the numbers of its [`WIDE`]
//! children. A tree has a power of two of leaves, so its root may have only two. Two states are the
//! same exactly when their roots are, since a number names one block or one node and nothing else. A
//! step changes few blocks, so a new state adds a node or two to the ones it shares with all the
//! others, where a row of its own takes hundreds of bytes.
//!
//! Every thread that expands states adds the trees of their steps ([`Reading::add`]). Two that add the
//! same block or node meet at the same free slot of its table, and the one that comes second takes the
//! number of the first. So a number says nothing of the order of the search, which names its states by
//! numbers of their own ([`Index`]). Nothing kept ever changes, and a table names a block or a node only
//! once its words are there. To make room or a wider tree a thread waits until no other reads.

use std::ops::Range;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, RwLock, RwLockReadGuard};

/// The words of a leaf.
pub(super) const LEAF: usize = 4;

/// The children of a node, except of a root that has two.
const WIDE: usize = 4;

/// The numbers of a node's children, two to a word.
const NODE: usize = WIDE / 2;

/// No number: missing from the tree so far, or no child.
const NONE: u32 = u32::MAX;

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

    #[inline]
    fn find(&self, hash: u64, same: impl Fn(u32) -> bool) -> Option<u32> {
        self.shards[Self::shard(hash)].find(hash, same)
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
    fn grow(&mut self, may_take: fn(u64) -> bool) -> bool {
        self.shards.iter_mut().zip(&self.taken).all(|(shard, taken)| {
            let taken = taken.0.load(Ordering::Relaxed);
            !shard.is_nearly_full(taken) || shard.grow(may_take) || !shard.is_full(taken)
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
    fn find(&self, hash: u64, same: impl Fn(u32) -> bool) -> Option<u32> {
        let tag = hash >> 32;
        let mut at = self.start(tag);
        loop {
            let slot = self.slots[at].load(Ordering::Acquire);
            if slot == 0 {
                return None;
            }
            let number = (slot as u32).wrapping_sub(1);
            if slot >> 32 == tag && same(number) {
                return Some(number);
            }
            at = self.after(at);
        }
    }

    #[inline]
    fn is_full(&self, taken: usize) -> bool {
        (taken + 1) * 4 > self.slots.len() * 3
    }

    fn is_nearly_full(&self, taken: usize) -> bool {
        (taken + 1) * 64 > self.slots.len() * 47
    }

    #[inline]
    fn put(&mut self, slot: u64) {
        let mut at = self.start(slot >> 32);
        while *self.slots[at].get_mut() != 0 {
            at = self.after(at);
        }
        *self.slots[at].get_mut() = slot;
    }

    /// Doubles a small part, and makes a large one a quarter larger.
    fn grow(&mut self, may_take: fn(u64) -> bool) -> bool {
        let had = self.slots.len();
        let size = if had < 4096 { had * 2 } else { had + had / 4 };
        if size > u32::MAX as usize || !may_take((size - had) as u64 * 8) {
            return false;
        }
        let Some(slots) = empty(size) else { return false };
        let old = std::mem::replace(&mut self.slots, slots);
        old.into_iter().map(AtomicU64::into_inner).filter(|&slot| slot != 0).for_each(|slot| self.put(slot));
        true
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

#[inline]
fn node_of(children: &[u32]) -> [u64; NODE] {
    let child = |k: usize| u64::from(children.get(k).copied().unwrap_or(NONE));
    std::array::from_fn(|k| child(2 * k) << 32 | child(2 * k + 1))
}

/// The levels of a tree from the leaves up to the root's children: where each starts among the
/// tree's numbers, how many it has, and how many of them make a node.
#[inline]
fn levels(leaves: usize) -> impl Iterator<Item = (usize, usize, usize)> {
    let (mut below, mut width) = (0, leaves);
    std::iter::from_fn(move || {
        let level = (below, width, width.min(WIDE));
        below += width;
        width /= level.2;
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

/// The fingerprints of a row, from scratch: what [`Reading::add`] gives in a tree of any width.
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
pub(crate) struct Read {
    padded: Vec<u64>,
    numbers: Vec<u32>,
}

impl Read {
    pub fn words(&self) -> &[u64] {
        &self.padded[1..1 + self.padded[0] as usize]
    }

    /// The fingerprints of the row, as `prints` gives them.
    pub fn prints(&self) -> (u64, u64) {
        self.padded.chunks(LEAF).enumerate().fold((0, 0), |(a, b), (at, block)| {
            let (x, y) = leaf_prints(at, block);
            (a.wrapping_add(x), b.wrapping_add(y))
        })
    }
}

/// The state of each root: one word for each number that a root may have, zero or the state plus one.
/// Only the search names states, and it reads its own names here without a lock.
#[derive(Default)]
pub(super) struct Index {
    names: Vec<Arc<[AtomicU32]>>,
}

impl Index {
    /// The state that `add` gave the root. A root past what the tree had then has none.
    #[inline]
    pub fn find(&self, root: u32) -> Option<usize> {
        named(&self.names, root).map(|id| id as usize)
    }

    /// Names `id` as the state whose root is `root`, if it is a number that can be kept.
    pub fn add(&mut self, root: u32, id: usize, tree: &Shared) -> bool {
        let Some(id) = u32::try_from(id).ok().filter(|&id| id != NONE) else { return false };
        if root as usize / NAMED >= self.names.len() {
            self.names.clone_from(&tree.read().names);
        }
        self.names[root as usize / NAMED][root as usize % NAMED].store(id + 1, Ordering::Relaxed);
        true
    }
}

#[inline]
fn named(names: &[Arc<[AtomicU32]>], root: u32) -> Option<u32> {
    names.get(root as usize / NAMED)?[root as usize % NAMED].load(Ordering::Relaxed).checked_sub(1)
}

/// What a thread needs of its own to add to the tree: numbers that it has taken, and room to work in.
#[derive(Default)]
pub(super) struct Room {
    blocks: Range<u32>,
    nodes: Range<u32>,
    numbers: Vec<u32>,
}

/// The tree that threads read and add to.
pub(super) struct Shared {
    tree: RwLock<Tree>,
    /// Whether the tree could not grow. It does not try again.
    full: AtomicBool,
}

impl Shared {
    pub fn new(tree: Tree) -> Self {
        Shared { tree: RwLock::new(tree), full: AtomicBool::new(false) }
    }

    pub fn read(&self) -> RwLockReadGuard<'_, Tree> {
        self.tree.read().unwrap_or_else(|e| e.into_inner())
    }

    /// The tree for a thread that reads and adds for a while. It may not call `read` at the same time.
    pub fn reading<'a>(&'a self, room: &'a mut Room) -> Reading<'a> {
        let tree = self.read();
        Reading { leaves: tree.leaves, tree: Some(tree), shared: self, room }
    }

    /// Adds a row, and gives its root. None if it is too wide or there is no room.
    pub fn add(&self, row: &[u64]) -> Option<u32> {
        Some(self.reading(&mut Room::default()).add(row, None)?.root)
    }

    fn change<T>(&self, change: impl FnOnce(&mut Tree) -> Option<T>) -> Option<T> {
        change(&mut self.tree.write().unwrap_or_else(|e| e.into_inner()))
    }

    fn grow(&self) -> bool {
        let grown = !self.full.load(Ordering::Relaxed) && self.change(|tree| tree.grow().then_some(())).is_some();
        if !grown {
            self.full.store(true, Ordering::Relaxed);
        }
        grown
    }

    /// See [`Tree::widen`].
    pub fn widen(&self, width: usize, roots: &[u32]) -> Option<(Vec<u32>, Index)> {
        self.change(|tree| tree.widen(width, roots))
    }

    /// The root now of a row that was added when the tree had `leaves` leaves.
    pub fn raise(&self, root: u32, leaves: usize) -> Option<u32> {
        self.change(|tree| tree.raise(root, leaves))
    }
}

/// See [`Shared::reading`].
pub(super) struct Reading<'a> {
    shared: &'a Shared,
    tree: Option<RwLockReadGuard<'a, Tree>>,
    leaves: usize,
    room: &'a mut Room,
}

/// A row that the tree has: its root, its fingerprints, and its state if the search has named one.
pub(super) struct Added {
    pub root: u32,
    pub prints: (u64, u64),
    pub known: Option<u32>,
}

impl Reading<'_> {
    pub fn tree(&self) -> &Tree {
        self.tree.as_ref().expect("the tree is read again once it has grown")
    }

    /// The leaves of the tree for which `add` gives roots.
    pub fn leaves(&self) -> usize {
        self.leaves
    }

    /// Adds a row. With `from`, the tree of the state the step left and its fingerprints, only the blocks
    /// that changed are looked up, and the nodes above them. None if there is no room, if the row is too
    /// wide, or if the tree has become wider since this began, and `from` may be of the tree before.
    #[inline]
    pub fn add(&mut self, row: &[u64], from: Option<(&Read, (u64, u64))>) -> Option<Added> {
        loop {
            let tree = self.tree.as_ref().expect("the tree is read again once it has grown");
            if tree.leaves != self.leaves || row.len() > tree.capacity() {
                return None;
            }
            if let Ok((root, prints)) = tree.add(row, from, self.room) {
                return Some(Added { root, prints, known: named(&tree.names, root) });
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
    /// How many leaves a tree has: a power of two.
    leaves: usize,
    blocks: Chunks,
    block_table: Table,
    nodes: Chunks,
    node_table: Table,
    /// See [`Index`].
    names: Vec<Arc<[AtomicU32]>>,
    may_take: fn(u64) -> bool,
}

impl Tree {
    /// A tree for rows of `width` words, or more where its leaves come to a power of two. Rows that
    /// fit one leaf need no node, and `widen` makes room for a longer one.
    pub fn new(width: usize, may_take: fn(u64) -> bool) -> Self {
        let leaves = (width + 1).div_ceil(LEAF).next_power_of_two();
        Tree { leaves, blocks: Chunks::new(), block_table: Table::new(), nodes: Chunks::new(), node_table: Table::new(), names: Vec::new(), may_take }
    }

    /// The memory that the names of the roots take.
    pub fn name_bytes(&self) -> usize {
        self.names.len() * NAMED * 4
    }

    /// The memory that the leaves, the nodes and their tables take.
    pub fn bytes(&self) -> usize {
        self.blocks.bytes() + self.block_table.bytes() + self.nodes.bytes() + self.node_table.bytes()
    }

    /// The most words a row may have: one says how many follow.
    pub fn capacity(&self) -> usize {
        self.leaves * LEAF - 1
    }

    /// How many leaves a state's tree has.
    pub fn leaves(&self) -> usize {
        self.leaves
    }

    #[inline]
    fn block(&self, number: u32) -> [u64; LEAF] {
        self.blocks.get(number as usize * LEAF).expect("a kept block")
    }

    #[inline]
    fn node(&self, number: u32) -> Option<[u64; NODE]> {
        self.nodes.get(number as usize * NODE)
    }

    #[inline]
    fn find_block(&self, block: &[u64], hash: u64) -> Option<u32> {
        self.block_table.find(hash, |n| same_leaf(&self.block(n), block))
    }

    #[inline]
    fn find_node(&self, children: &[u32]) -> Option<u32> {
        let node = node_of(children);
        self.node_table.find(hash_block(&node), |n| self.node(n) == Some(node))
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
    fn add_node(&self, children: &[u32], room: &mut Range<u32>) -> Result<u32, Short> {
        let node = node_of(children);
        let next = || {
            let number = next_of(room, &self.nodes, NODE)?;
            self.nodes.set(number as usize * NODE, &node);
            Some(number)
        };
        let (number, new) = self.node_table.find_or_add(hash_block(&node), |n| self.node(n) == Some(node), next)?;
        room.start += u32::from(new);
        Ok(number)
    }

    /// Makes room for one more of each, if there may be: every number is less than `NONE`, as a
    /// chunk of numbers is only added if all of them are.
    fn grow(&mut self) -> bool {
        let numbered = |chunks: &Chunks, each: usize| !chunks.is_full() || (chunks.len() + CHUNK) / each < NONE as usize;
        numbered(&self.blocks, LEAF) && numbered(&self.nodes, NODE)
            && self.blocks.grow(self.may_take) && self.nodes.grow(self.may_take)
            && self.block_table.grow(self.may_take) && self.node_table.grow(self.may_take)
            && self.name(self.leaves)
    }

    /// Makes room for the name of every number that a root of `leaves` leaves may have.
    fn name(&mut self, leaves: usize) -> bool {
        let numbers = if leaves == 1 { self.blocks.chunks.len() * CHUNK / LEAF } else { self.nodes.chunks.len() * CHUNK / NODE };
        while self.names.len() * NAMED < numbers {
            if !(self.may_take)(NAMED as u64 * 4) {
                return false;
            }
            self.names.push((0..NAMED).map(|_| AtomicU32::new(0)).collect());
        }
        true
    }

    /// What `add` gives, once there is room for it.
    fn growing(&mut self, mut add: impl FnMut(&Self) -> Result<u32, Short>) -> Option<u32> {
        loop {
            if let Ok(number) = add(self) {
                return Some(number);
            }
            self.grow().then_some(())?;
        }
    }

    /// Makes the tree wide enough for a row of `width` words, and gives the new root of each state
    /// in `roots`, whose new leaves are zeros, with their index. None, with the tree as wide as before,
    /// when there is no room.
    pub fn widen(&mut self, width: usize, roots: &[u32]) -> Option<(Vec<u32>, Index)> {
        let mut all = Vec::new();
        all.try_reserve_exact(roots.len()).ok()?;
        all.extend_from_slice(roots);
        let (mut leaves, mut room) = (self.leaves, Room::default());
        while leaves * LEAF - 1 < width {
            let zeros = self.zeros(Self::beside(leaves))?;
            for root in &mut all {
                let children = self.doubled(*root, leaves, zeros)?;
                *root = self.growing(|tree| tree.add_node(&children, &mut room.nodes))?;
            }
            leaves *= 2;
        }
        let had = std::mem::take(&mut self.names);
        if !self.name(leaves) {
            self.names = had;
            return None;
        }
        for (id, &root) in all.iter().enumerate() {
            self.names[root as usize / NAMED][root as usize % NAMED].store(id as u32 + 1, Ordering::Relaxed);
        }
        self.leaves = leaves;
        Some((all, Index { names: self.names.clone() }))
    }

    /// See [`Shared::raise`].
    fn raise(&mut self, mut root: u32, mut leaves: usize) -> Option<u32> {
        while leaves < self.leaves {
            let zeros = self.zeros(Self::beside(leaves))?;
            let children = self.doubled(root, leaves, zeros)?;
            root = self.growing(|tree| tree.add_node(&children, &mut (0..0)))?;
            leaves *= 2;
        }
        Some(root)
    }

    /// How many leaves each tree of zeros has that joins a root of `leaves` leaves when they double: as
    /// many as the root, or as each of its children when it has two, which get two more beside them.
    fn beside(leaves: usize) -> usize {
        if leaves.ilog2().is_multiple_of(2) { leaves } else { leaves / 2 }
    }

    /// The children of the root of twice as many leaves.
    fn doubled(&self, root: u32, leaves: usize, zeros: u32) -> Option<[u32; WIDE]> {
        if Self::beside(leaves) == leaves {
            return Some([root, zeros, NONE, NONE]);
        }
        let [two, _] = self.node(root)?;
        Some([(two >> 32) as u32, two as u32, zeros, zeros])
    }

    /// The root of a tree of zeros, whose leaves are a power of `WIDE`.
    fn zeros(&mut self, leaves: usize) -> Option<u32> {
        let mut number = self.growing(|tree| tree.add_block(&[0; LEAF], hash_block(&[0; LEAF]), &mut (0..0)))?;
        for _ in 0..leaves.ilog(WIDE) {
            number = self.growing(|tree| tree.add_node(&[number; WIDE], &mut (0..0)))?;
        }
        Some(number)
    }

    /// The same, for a tree that has grown past that width and so has it.
    fn kept_zeros(&self, leaves: usize) -> Option<u32> {
        let leaf = [0; LEAF];
        (0..leaves.ilog(WIDE)).try_fold(self.find_block(&leaf, hash_block(&leaf))?, |number, _| self.find_node(&[number; WIDE]))
    }

    /// The root now of a state that the search kept and whose root was `root` when the tree had `leaves`
    /// leaves.
    pub fn risen(&self, mut root: u32, mut leaves: usize) -> Option<u32> {
        while leaves < self.leaves {
            root = self.find_node(&self.doubled(root, leaves, self.kept_zeros(Self::beside(leaves))?)?)?;
            leaves *= 2;
        }
        Some(root)
    }

    /// See [`Reading::add`]. The row fits.
    fn add(&self, row: &[u64], from: Option<(&Read, (u64, u64))>, room: &mut Room) -> Result<(u32, (u64, u64)), Short> {
        let Room { blocks, nodes, numbers } = room;
        numbers.clear();
        let mut prints = from.map_or((0, 0), |(_, prints)| prints);
        let old = from.map(|(read, _)| read);
        // The padded row is the length, the row and zeros: a leaf past the first lies in the row
        // itself, up to the one that ends it.
        let mut edge = [0u64; LEAF];
        for at in 0..self.leaves {
            let (first, last) = ((at * LEAF).max(1) - 1, ((at + 1) * LEAF - 1).min(row.len()));
            let block: &[u64; LEAF] = if at > 0 && last == first + LEAF {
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
            if let Some(old) = old {
                let words = &old.padded[at * LEAF..(at + 1) * LEAF];
                if same_leaf(words, block) {
                    numbers.push(old.numbers[at]);
                    continue;
                }
                let (x, y) = leaf_prints(at, words);
                prints = (prints.0.wrapping_sub(x), prints.1.wrapping_sub(y));
            }
            let hash = hash_block(block);
            let (x, y) = prints_of(at, block, hash);
            prints = (prints.0.wrapping_add(x), prints.1.wrapping_add(y));
            numbers.push(self.add_block(block, hash, blocks)?);
        }
        for (below, width, wide) in levels(self.leaves) {
            for j in 0..width / wide {
                let at = below + wide * j;
                let children = &numbers[at..at + wide];
                let number = match old.filter(|old| old.numbers[at..at + wide] == *children) {
                    Some(old) => old.numbers[below + width + j],
                    None => self.add_node(children, nodes)?,
                };
                numbers.push(number);
            }
        }
        Ok((*numbers.last().expect("a tree has a root"), prints))
    }

    /// The row whose root this is, with its tree.
    pub fn read(&self, root: u32) -> Option<Read> {
        let mut numbers = vec![NONE; size(self.leaves)];
        let mut top = numbers.len() - 1;
        numbers[top] = root;
        // From the root down: level by level, each node's children are just below it.
        let (mut width, mut wide) = (1, if self.leaves.ilog2().is_multiple_of(2) { WIDE } else { 2 });
        while width < self.leaves {
            let below = top - wide * width;
            for j in 0..width {
                let node = self.node(numbers[top + j])?;
                for (k, child) in numbers[below + wide * j..][..wide].iter_mut().enumerate() {
                    *child = (node[k / 2] >> (32 * (1 - k % 2))) as u32;
                }
            }
            top = below;
            width *= wide;
            wide = WIDE;
        }
        let mut padded = Vec::with_capacity(self.leaves * LEAF);
        for &number in &numbers[..self.leaves] {
            padded.extend(self.blocks.get::<LEAF>(number as usize * LEAF)?);
        }
        usize::try_from(padded[0]).ok().filter(|&n| n <= self.capacity())?;
        Some(Read { padded, numbers })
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
    fn a_tree_that_grows_wider_keeps_its_rows_and_the_roots_given_before() {
        for narrow in [true, false] {
            grows_wider(narrow);
        }
    }

    fn grows_wider(narrow: bool) {
        let tree = shared(if narrow { 3 } else { 20 }, |_| true);
        let rows: Vec<_> = (0..40).map(|seed| if narrow { vec![seed; 1 + seed as usize % 3] } else { row(seed, 20 + seed as usize % 11) }).collect();
        // The search has named the first half.
        let before: Vec<_> = rows.iter().map(|r| add(&tree, r)).collect();
        let had = tree.read().leaves();
        let kept: Vec<u32> = before[..20].iter().map(|added| added.root).collect();
        let wide = row(3, 200);
        assert!(tree.add(&wide).is_none());
        let mut room = Room::default();
        let mut late = tree.reading(&mut room);
        late.tree = None;
        let (roots, index) = tree.widen(wide.len(), &kept).unwrap();
        late.tree = Some(tree.read());
        assert!(late.add(&rows[0], None).is_none(), "a thread that began before gives no root of another width");
        drop(late);
        assert!((0..roots.len()).all(|id| index.find(roots[id]) == Some(id)));
        let wide_root = tree.add(&wide).unwrap();
        assert_eq!(tree.read().read(wide_root).unwrap().words(), wide);
        assert_eq!(tree.read().read(wide_root).unwrap().prints(), super::prints(&wide));
        assert!(kept.iter().zip(&roots).all(|(&root, &now)| tree.read().risen(root, had) == Some(now)));
        for (at, (r, before)) in rows.iter().zip(before).enumerate() {
            let root = tree.raise(before.root, had).unwrap();
            let now = add(&tree, r);
            assert_eq!((now.root, now.prints), (root, before.prints), "{at}");
            assert_eq!(now.known.map(|id| id as usize), (at < 20).then_some(at));
            assert!(roots.get(at).is_none_or(|&kept| kept == root), "{at}");
            assert_eq!(tree.read().read(root).unwrap().words(), r);
            assert_eq!(tree.read().read(root).unwrap().prints(), before.prints);
        }
    }

    #[test]
    fn equal_rows_have_equal_roots_and_read_back() {
        let tree = shared(100, |_| true);
        let mut index = Index::default();
        let rows: Vec<_> = (0..50).map(|seed| row(seed, 100 - (seed as usize % 3))).collect();
        let mut roots = Vec::new();
        for (id, r) in rows.iter().enumerate() {
            let Added { root, prints, known } = add(&tree, r);
            assert_eq!((prints, known, index.find(root)), (super::prints(r), None, None));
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
        let Added { root, prints, .. } = add(&tree, &first);
        let read = tree.read().read(root).unwrap();
        let mut next = first.clone();
        next[17] = 99;
        next[150] = 0;
        next.push(5);
        let step = tree.reading(&mut Room::default()).add(&next, Some((&read, prints))).unwrap();
        let whole = add(&tree, &next);
        assert_eq!((step.root, step.prints), (whole.root, whole.prints));
        assert_eq!(step.prints, super::prints(&next));
        assert_eq!(tree.read().read(step.root).unwrap().words(), next);
        assert!(tree.add(&vec![1; 1000]).is_none(), "too wide for this tree");
        let mut wide = first.clone();
        wide.extend([7; 40]);
        assert_eq!(tree.read().read(tree.add(&wide).unwrap()).unwrap().words(), wide);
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
}
