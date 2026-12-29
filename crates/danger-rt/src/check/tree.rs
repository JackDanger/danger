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
/// of the first two children, which every root has.
const NUMBERS: u32 = 1 << 30;

/// Set in a root that is a node: a row of one leaf has its block for a root.
const TALL: u32 = 1 << 31;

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

/// The states of the roots that are blocks, and of those that are nodes: one word for each number that
/// a root may have, zero or the state plus one.
#[derive(Clone, Default)]
struct Names([Vec<Arc<[AtomicU32]>>; 2]);

impl Names {
    #[inline]
    fn get(&self, root: u32) -> Option<&AtomicU32> {
        let number = (root & !TALL) as usize;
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
        self.names.get(root).expect("the tree has a name for each root it gave").store(id + 1, Ordering::Relaxed);
        true
    }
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
    /// Whether nothing is added any more.
    over: AtomicBool,
}

impl Shared {
    pub fn new(tree: Tree) -> Self {
        Shared { tree: RwLock::new(tree), full: AtomicBool::new(false), over: AtomicBool::new(false) }
    }

    pub fn read(&self) -> RwLockReadGuard<'_, Tree> {
        self.tree.read().unwrap_or_else(|e| e.into_inner())
    }

    /// Forgets all that only finds or names a tree, once the search is over. The rows are still read back.
    pub fn finish(&self) {
        self.over.store(true, Ordering::Relaxed);
        let mut tree = self.tree.write().unwrap_or_else(|e| e.into_inner());
        (tree.block_table, tree.node_table, tree.names) = (Table::new(), Table::new(), Names::default());
    }

    /// The tree for a thread that reads and adds for a while. It may not call `read` at the same time.
    pub fn reading<'a>(&'a self, room: &'a mut Room) -> Reading<'a> {
        Reading { tree: Some(self.read()), shared: self, room }
    }

    /// Adds a row, and gives its root. None if there is no room.
    pub fn add(&self, row: &[u64]) -> Option<u32> {
        Some(self.reading(&mut Room::default()).add(row, None)?.root)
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

    /// Adds a row. With `from`, the tree of the state the step left and its fingerprints, only the blocks
    /// that changed are looked up, and the nodes above them. None if there is no room, or if the row is wider
    /// than any tree may be.
    #[inline]
    pub fn add(&mut self, row: &[u64], from: Option<(&Read, (u64, u64))>) -> Option<Added> {
        loop {
            let tree = self.tree.as_ref().expect("the tree is read again once it has grown");
            if row.len() >= MOST_LEAVES * LEAF || self.shared.over.load(Ordering::Relaxed) {
                return None;
            }
            if let Ok((root, prints)) = tree.add(row, from, self.room) {
                return Some(Added { root, prints, known: tree.names.find(root) });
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
    node_table: Table,
    names: Names,
    may_take: fn(u64) -> bool,
}

impl Tree {
    /// A tree for rows of about `width` words. A shorter one has as many leaves, so that it shares nodes
    /// with the others, and a longer one more. Rows that fit one leaf need no node.
    pub fn new(width: usize, may_take: fn(u64) -> bool) -> Self {
        let least = (width + 1).div_ceil(LEAF).next_power_of_two();
        Tree { least, blocks: Chunks::new(), block_table: Table::new(), nodes: Chunks::new(), node_table: Table::new(), names: Names::default(), may_take }
    }

    /// The memory that the names of the roots take.
    pub fn name_bytes(&self) -> usize {
        self.names.0.iter().map(Vec::len).sum::<usize>() * NAMED * 4
    }

    /// The memory that the leaves, the nodes and their tables take.
    pub fn bytes(&self) -> usize {
        self.blocks.bytes() + self.block_table.bytes() + self.nodes.bytes() + self.node_table.bytes()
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
        self.nodes.get(number as usize * NODE)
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
        let next = || {
            let number = next_of(room, &self.nodes, NODE)?;
            self.nodes.set(number as usize * NODE, &node);
            Some(number)
        };
        let (number, new) = self.node_table.find_or_add(hash_block(&node), |n| self.node(n) == Some(node), next)?;
        room.start += u32::from(new);
        Ok(number)
    }

    /// Makes room for one more of each, if there may be: every number is less than `NUMBERS`, as a
    /// chunk of numbers is only added if all of them are.
    fn grow(&mut self) -> bool {
        let numbered = |chunks: &Chunks, each: usize| !chunks.is_full() || (chunks.len() + CHUNK) / each <= NUMBERS as usize;
        numbered(&self.blocks, LEAF) && numbered(&self.nodes, NODE)
            && self.blocks.grow(self.may_take) && self.nodes.grow(self.may_take)
            && self.block_table.grow(self.may_take) && self.node_table.grow(self.may_take)
            && self.name()
    }

    /// Makes room for the name of every number that a root may have.
    fn name(&mut self) -> bool {
        let blocks = if self.least == 1 { self.blocks.chunks.len() * CHUNK / LEAF } else { 0 };
        let nodes = self.nodes.chunks.len() * CHUNK / NODE;
        for (names, numbers) in self.names.0.iter_mut().zip([blocks, nodes]) {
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
    fn add(&self, row: &[u64], from: Option<(&Read, (u64, u64))>, room: &mut Room) -> Result<(u32, (u64, u64)), Short> {
        let Room { blocks, nodes, numbers } = room;
        numbers.clear();
        let mut prints = from.map_or((0, 0), |(_, prints)| prints);
        let old = from.map(|(read, _)| read);
        // The padded row is the length, the row and zeros: a leaf past the first lies in the row
        // itself, up to the one that ends it.
        let mut edge = [0u64; LEAF];
        let leaves = self.leaves(row.len());
        for at in 0..leaves {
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
            if let Some((old, words)) = old.and_then(|old| Some((old, old.padded.get(at * LEAF..(at + 1) * LEAF)?))) {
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
        for (at, words) in old.iter().flat_map(|old| old.padded.chunks(LEAF)).enumerate().skip(leaves) {
            let (x, y) = leaf_prints(at, words);
            prints = (prints.0.wrapping_sub(x), prints.1.wrapping_sub(y));
        }
        let old = old.filter(|old| old.padded.len() == leaves * LEAF);
        for (below, width, wide) in levels(leaves) {
            for j in 0..width / wide {
                let at = below + wide * j;
                let children = &numbers[at..at + wide];
                let number = match old.filter(|old| old.numbers[at..at + wide] == *children) {
                    Some(old) => old.numbers[below + width + j],
                    None if width == wide => {
                        let [first, rest] = node_of(children);
                        self.add_node([first | height(leaves), rest], nodes)? | TALL
                    }
                    None => self.add_node(node_of(children), nodes)?,
                };
                numbers.push(number);
            }
        }
        Ok((*numbers.last().expect("a tree has a root"), prints))
    }

    /// The row whose root this is, with its tree.
    pub fn read(&self, root: u32) -> Option<Read> {
        let mut leaves = 1;
        if root & TALL != 0 {
            let [first, _] = self.node(root & !TALL)?;
            leaves <<= first >> 62 | (first >> 30 & 3) << 2;
        }
        let mut numbers = vec![NONE; size(leaves)];
        let mut top = numbers.len() - 1;
        numbers[top] = root;
        // From the root down: level by level, each node's children are just below it.
        let (mut width, mut wide) = (1, if leaves.ilog2().is_multiple_of(2) { WIDE } else { 2 });
        while width < leaves {
            let below = top - wide * width;
            for j in 0..width {
                let mut node = self.node(numbers[top + j] & !TALL)?;
                if width == 1 {
                    node[0] ^= height(leaves);
                }
                for (k, child) in numbers[below + wide * j..][..wide].iter_mut().enumerate() {
                    *child = (node[k / 2] >> (32 * (1 - k % 2))) as u32;
                }
            }
            top = below;
            width *= wide;
            wide = WIDE;
        }
        let mut padded = Vec::with_capacity(leaves * LEAF);
        for &number in &numbers[..leaves] {
            padded.extend(self.blocks.get::<LEAF>(number as usize * LEAF)?);
        }
        usize::try_from(padded[0]).ok().filter(|&n| n < leaves * LEAF)?;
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
    fn rows_of_all_widths_share_a_tree_and_each_has_its_own_root() {
        for least in [1, 3, 4, 20, 70] {
            let tree = shared(least, |_| true);
            let rows: Vec<Vec<u64>> = (0..600).map(|k| (0..k as u64 % 150).map(|j| if j * 7 % 11 < k as u64 / 150 { j % 3 } else { 0 }).collect()).collect();
            let mut index = Index::default();
            let mut names: Vec<(Vec<u64>, u32, (u64, u64))> = Vec::new();
            for r in &rows {
                let scratch = add(&tree, r);
                assert_eq!(scratch.prints, super::prints(r));
                assert_eq!(tree.read().read(scratch.root).unwrap().words(), r);
                // From a state of any width, narrower or wider.
                for (before, root, prints) in names.iter().rev().step_by(37).take(6) {
                    let read = tree.read().read(*root).unwrap();
                    assert_eq!((read.words(), read.prints()), (&before[..], *prints));
                    let step = tree.reading(&mut Room::default()).add(r, Some((&read, *prints))).unwrap();
                    assert_eq!((step.root, step.prints, step.known), (scratch.root, scratch.prints, scratch.known));
                }
                let had = names.iter().position(|(kept, _, _)| kept == r);
                assert_eq!((had, had), (scratch.known.map(|id| id as usize), index.find(scratch.root)));
                if had.is_none() {
                    assert!(index.add(scratch.root, names.len(), &tree));
                    names.push((r.clone(), scratch.root, scratch.prints));
                }
            }
            let mut roots: Vec<u32> = names.iter().map(|(_, root, _)| *root).collect();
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
