//! Every state kept, as a tree of shared blocks (the collapse compression of SPIN and LTSmin).
//!
//! A row of words is cut into blocks of [`LEAF`] words, and the blocks are the leaves of a tree. Each
//! distinct block is kept once, and so is each distinct node, which is the numbers of its [`WIDE`]
//! children. A tree has a power of two of leaves, so its root may have only two. Two states are the
//! same exactly when their roots are, since a number names one block or one node and nothing else. A step changes few blocks, so a new
//! state adds a node or two to the ones it shares with all the others, where a row of its own takes
//! hundreds of bytes.
//!
//! Only the explorer's thread adds blocks and nodes. At the same time the threads that expand states
//! look up what their steps' trees already have ([`Tree::shape`]). They may miss what was just added,
//! and the explorer looks again before it adds what is missing ([`Tree::finish`]), in the order of the
//! search, so the numbers do not depend on the threads. Nothing kept ever changes, and a table names
//! a block or a node only once its words are there. To make room ([`Tree::grow`]) or a wider tree the
//! explorer waits until no thread reads.

use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{RwLock, RwLockReadGuard};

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

    /// Adds `words`, which do not cross a chunk's end. Only one thread does, and only if there is room.
    fn push(&self, words: &[u64]) {
        let len = self.len();
        let chunk = &self.chunks[len / CHUNK][len % CHUNK..];
        chunk.iter().zip(words).for_each(|(kept, word)| kept.store(*word, Ordering::Relaxed));
        self.len.store(len + words.len(), Ordering::Relaxed);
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
}

impl Table {
    fn new() -> Self {
        Table { shards: (0..SHARDS).map(|_| Shard::new()).collect() }
    }

    #[inline]
    fn shard(hash: u64) -> usize {
        hash as usize % SHARDS
    }

    #[inline]
    fn find(&self, hash: u64, same: impl Fn(u32) -> bool) -> Option<u32> {
        self.shards[Self::shard(hash)].find(hash, same)
    }

    fn is_full(&self, hash: u64) -> bool {
        self.shards[Self::shard(hash)].is_full()
    }

    /// Adds a number that `find` did not find. Only one thread does, and only if there is room.
    fn add(&self, hash: u64, number: u32) {
        self.shards[Self::shard(hash)].add(hash, number);
    }

    /// Makes room in each part that has none, and in those that soon have none, as all fill alike.
    fn grow(&mut self, may_take: fn(u64) -> bool) -> bool {
        self.shards.iter_mut().filter(|shard| shard.is_nearly_full()).all(|shard| shard.grow(may_take) || !shard.is_full())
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
    len: AtomicUsize,
}

fn empty(size: usize) -> Option<Vec<AtomicU64>> {
    let mut slots = Vec::new();
    slots.try_reserve_exact(size).ok()?;
    slots.resize_with(size, || AtomicU64::new(0));
    Some(slots)
}

impl Shard {
    fn new() -> Self {
        Shard { slots: (0..64).map(|_| AtomicU64::new(0)).collect(), len: AtomicUsize::new(0) }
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
    fn is_full(&self) -> bool {
        (self.len.load(Ordering::Relaxed) + 1) * 4 > self.slots.len() * 3
    }

    fn is_nearly_full(&self) -> bool {
        (self.len.load(Ordering::Relaxed) + 1) * 64 > self.slots.len() * 47
    }

    fn add(&self, hash: u64, number: u32) {
        self.put((hash >> 32) << 32 | (number as u64 + 1));
        self.len.store(self.len.load(Ordering::Relaxed) + 1, Ordering::Relaxed);
    }

    #[inline]
    fn put(&self, slot: u64) {
        let mut at = self.start(slot >> 32);
        while self.slots[at].load(Ordering::Relaxed) != 0 {
            at = self.after(at);
        }
        self.slots[at].store(slot, Ordering::Release);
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

/// The fingerprints of a row, from scratch: what [`Tree::shape`] gives in a tree of any width.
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

/// A step's tree as far as it is already kept: its root when the tree has every node of it, or else
/// where the rest of it is among the [`Shapes`].
#[derive(Clone, Copy)]
pub(crate) struct Shape {
    root: u32,
    leaves: u32,
    numbers: u32,
    /// Its first new leaf, and the one after its last.
    blocks: (u32, u32),
}

impl Shape {
    /// The root, when the tree already has every node of it.
    pub fn root(&self) -> Option<u32> {
        (self.root != NONE).then_some(self.root)
    }
}

/// What the trees of many steps lack, one after the other, so that a thread hands them all on at once
/// and their room is used again.
#[derive(Default)]
pub(crate) struct Shapes {
    /// The leaves that the tree did not have, as their place in their tree and words.
    blocks: Vec<(u32, [u64; LEAF])>,
    /// The number of each leaf and node of a tree, from the leaves up to the root, which is last, and
    /// `NONE` where the tree does not have it yet.
    numbers: Vec<u32>,
}

impl Shapes {
    /// Where the next shape starts, for `end_at`.
    pub fn end(&self) -> (usize, usize) {
        (self.blocks.len(), self.numbers.len())
    }

    pub fn end_at(&mut self, (blocks, numbers): (usize, usize)) {
        self.blocks.truncate(blocks);
        self.numbers.truncate(numbers);
    }
}

/// A state's tree, as the numbers of its leaves and nodes in the order of [`Shapes`], and its row with
/// its length before it and zeros after it.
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

/// The state whose root is a given one, for the states that `roots` names.
pub(super) struct Index {
    table: Table,
}

impl Index {
    pub fn new() -> Self {
        Index { table: Table::new() }
    }

    pub fn bytes(&self) -> usize {
        self.table.bytes()
    }

    #[inline]
    pub fn find(&self, root: u32, roots: &[u32]) -> Option<usize> {
        self.table.find(mix(root as u64), |id| roots[id as usize] == root).map(|id| id as usize)
    }

    /// Adds `id`, the next state, whose root is `root`, if there is room.
    pub fn add(&mut self, root: u32, id: usize, may_take: fn(u64) -> bool) -> bool {
        let Some(number) = u32::try_from(id).ok().filter(|&n| n != NONE) else { return false };
        let hash = mix(root as u64);
        if self.table.is_full(hash) && !self.table.grow(may_take) {
            return false;
        }
        self.table.add(hash, number);
        true
    }
}

/// The tree that the explorer adds to while other threads read it.
pub(super) struct Shared(RwLock<Tree>);

impl Shared {
    pub fn new(tree: Tree) -> Self {
        Shared(RwLock::new(tree))
    }

    pub fn read(&self) -> RwLockReadGuard<'_, Tree> {
        self.0.read().unwrap_or_else(|e| e.into_inner())
    }

    /// Adds a row, and gives its root. None if it is too wide or there is no room.
    pub fn add(&self, row: &[u64]) -> Option<u32> {
        let mut room = Shapes::default();
        let shaped = self.read().shape(row, None, &mut room);
        self.finish(shaped?.0, &mut room)
    }

    /// Adds what `shape` lacks, which is in `room`, and gives its root. None once there is no room.
    pub fn finish(&self, shape: Shape, room: &mut Shapes) -> Option<u32> {
        loop {
            if let Ok(root) = self.read().finish(shape, room) {
                return Some(root);
            }
            self.0.write().unwrap_or_else(|e| e.into_inner()).grow().then_some(())?;
        }
    }

    /// See [`Tree::widen`].
    pub fn widen(&self, width: usize, roots: &[u32]) -> Option<(Vec<u32>, Index)> {
        self.0.write().unwrap_or_else(|e| e.into_inner()).widen(width, roots)
    }
}

pub(super) struct Tree {
    /// How many leaves a tree has: a power of two.
    leaves: usize,
    blocks: Chunks,
    block_table: Table,
    nodes: Chunks,
    node_table: Table,
    may_take: fn(u64) -> bool,
}

impl Tree {
    /// A tree for rows of `width` words, or more where its leaves come to a power of two. Rows that
    /// fit one leaf need no node, and `widen` makes room for a longer one.
    pub fn new(width: usize, may_take: fn(u64) -> bool) -> Self {
        let leaves = (width + 1).div_ceil(LEAF).next_power_of_two();
        Tree { leaves, blocks: Chunks::new(), block_table: Table::new(), nodes: Chunks::new(), node_table: Table::new(), may_take }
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

    fn add_block(&self, block: &[u64]) -> Result<u32, Short> {
        let hash = hash_block(block);
        if let Some(found) = self.find_block(block, hash) {
            return Ok(found);
        }
        if self.blocks.is_full() || self.block_table.is_full(hash) {
            return Err(Short);
        }
        let number = (self.blocks.len() / LEAF) as u32;
        // Kept before the table names it, so that it never names a missing block.
        self.blocks.push(block);
        self.block_table.add(hash, number);
        Ok(number)
    }

    fn add_node(&self, children: &[u32]) -> Result<u32, Short> {
        let node = node_of(children);
        let hash = hash_block(&node);
        if let Some(found) = self.node_table.find(hash, |n| self.node(n) == Some(node)) {
            return Ok(found);
        }
        if self.nodes.is_full() || self.node_table.is_full(hash) {
            return Err(Short);
        }
        let number = (self.nodes.len() / NODE) as u32;
        self.nodes.push(&node);
        self.node_table.add(hash, number);
        Ok(number)
    }

    /// Makes room for one more of each, if there may be: every number is less than `NONE`, as a
    /// chunk of numbers is only added if all of them are.
    fn grow(&mut self) -> bool {
        let numbered = |chunks: &Chunks, each: usize| !chunks.is_full() || (chunks.len() + CHUNK) / each < NONE as usize;
        numbered(&self.blocks, LEAF) && numbered(&self.nodes, NODE)
            && self.blocks.grow(self.may_take) && self.nodes.grow(self.may_take)
            && self.block_table.grow(self.may_take) && self.node_table.grow(self.may_take)
    }

    /// What `add` gives, once there is room for it.
    fn growing(&mut self, add: impl Fn(&Self) -> Result<u32, Short>) -> Option<u32> {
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
        let mut leaves = self.leaves;
        while leaves * LEAF - 1 < width {
            let zeros = self.zeros(Self::beside(leaves))?;
            for root in &mut all {
                let children = self.doubled(*root, leaves, zeros)?;
                *root = self.growing(|tree| tree.add_node(&children))?;
            }
            leaves *= 2;
        }
        let mut index = Index::new();
        for (id, &root) in all.iter().enumerate() {
            index.add(root, id, self.may_take).then_some(())?;
        }
        self.leaves = leaves;
        Some((all, index))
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
        let mut number = self.growing(|tree| tree.add_block(&[0; LEAF]))?;
        for _ in 0..leaves.ilog(WIDE) {
            number = self.growing(|tree| tree.add_node(&[number; WIDE]))?;
        }
        Some(number)
    }

    /// The same, for a tree that has grown past that width and so has it.
    fn kept_zeros(&self, leaves: usize) -> Option<u32> {
        let leaf = [0; LEAF];
        (0..leaves.ilog(WIDE)).try_fold(self.find_block(&leaf, hash_block(&leaf))?, |number, _| self.find_node(&[number; WIDE]))
    }

    /// The root now of a state whose root was `root` when the tree had `leaves` leaves.
    pub fn risen(&self, mut root: u32, mut leaves: usize) -> Option<u32> {
        while leaves < self.leaves {
            root = self.find_node(&self.doubled(root, leaves, self.kept_zeros(Self::beside(leaves))?)?)?;
            leaves *= 2;
        }
        Some(root)
    }

    /// The numbers of a shape that was made when the tree had `had` leaves, as they are now.
    fn widened(&self, mut numbers: Vec<u32>, mut had: usize) -> Option<Vec<u32>> {
        while had < self.leaves {
            let mut wider = Vec::with_capacity(size(2 * had));
            let whole = levels(had).map(|(below, width, _)| (below, width)).chain([(numbers.len() - 1, 1)]);
            // A root of two gives way to one of its children and two more beside them.
            for (below, width) in whole.filter(|(_, width)| (had / width).ilog2().is_multiple_of(2)) {
                wider.extend_from_slice(&numbers[below..below + width]);
                wider.extend(std::iter::repeat_n(self.kept_zeros(had / width)?, width));
            }
            wider.push(NONE);
            numbers = wider;
            had *= 2;
        }
        Some(numbers)
    }

    /// What the tree has of `row`'s, and its fingerprints. With `from`, the tree of the state the
    /// step left and its fingerprints, only the blocks that changed are looked up, and the nodes
    /// above them. What the tree lacks goes to the end of `room`.
    pub fn shape(&self, row: &[u64], from: Option<(&Read, (u64, u64))>, room: &mut Shapes) -> Option<(Shape, (u64, u64))> {
        if row.len() > self.capacity() {
            return None;
        }
        let begun = room.end();
        room.numbers.reserve(size(self.leaves));
        let numbers = &mut room.numbers;
        let mut prints = from.map_or((0, 0), |(_, prints)| prints);
        let old = from.map(|(read, _)| read);
        // The padded row is the length, the row and zeros: a leaf past the first lies in the row
        // itself, up to the one that ends it.
        let mut edge = [0u64; LEAF];
        for at in 0..self.leaves {
            let (first, last) = ((at * LEAF).max(1) - 1, ((at + 1) * LEAF - 1).min(row.len()));
            let block: &[u64] = if at > 0 && last == first + LEAF {
                &row[first..last]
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
            match self.find_block(block, hash) {
                Some(number) => numbers.push(number),
                None => {
                    numbers.push(NONE);
                    room.blocks.push((at as u32, block.try_into().unwrap()));
                }
            }
        }
        for (below, width, wide) in levels(self.leaves) {
            for j in 0..width / wide {
                let at = below + wide * j;
                let children = &numbers[begun.1 + at..][..wide];
                let number = if children.contains(&NONE) {
                    NONE
                } else if let Some(old) = old.filter(|old| old.numbers[at..at + wide] == *children) {
                    old.numbers[below + width + j]
                } else {
                    self.find_node(children).unwrap_or(NONE)
                };
                numbers.push(number);
            }
        }
        let root = *numbers.last().expect("a tree has a root");
        if root != NONE {
            room.end_at(begun);
        }
        let shape = Shape { root, leaves: self.leaves as u32, numbers: begun.1 as u32, blocks: (begun.0 as u32, room.blocks.len() as u32) };
        Some((shape, prints))
    }

    /// Adds what `shape` lacks, and gives its root. When there is no room it goes on from there once
    /// the tree has grown.
    fn finish(&self, shape: Shape, room: &mut Shapes) -> Result<u32, Short> {
        let leaves = shape.leaves as usize;
        if shape.root != NONE {
            return Ok(self.risen(shape.root, leaves).expect("a wider tree has every root"));
        }
        let numbers = &mut room.numbers[shape.numbers as usize..][..size(leaves)];
        let mut wider = Vec::new();
        let numbers = if leaves == self.leaves {
            numbers
        } else {
            wider.extend(self.widened(numbers.to_vec(), leaves).expect("a wider tree has every tree of zeros"));
            &mut wider[..]
        };
        for (at, block) in &room.blocks[shape.blocks.0 as usize..shape.blocks.1 as usize] {
            numbers[*at as usize] = self.add_block(block)?;
        }
        for (below, width, wide) in levels(self.leaves) {
            for j in 0..width / wide {
                let (at, here) = (below + wide * j, below + width + j);
                if numbers[here] == NONE {
                    numbers[here] = self.add_node(&numbers[at..at + wide])?;
                }
            }
        }
        Ok(*numbers.last().expect("a tree has a root"))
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

#[cfg(test)]
mod tests {
    use super::*;

    fn shared(width: usize, may_take: fn(u64) -> bool) -> Shared {
        Shared::new(Tree::new(width, may_take))
    }

    fn row(seed: u64, width: usize) -> Vec<u64> {
        (0..width as u64).map(|k| if (k * 7 + seed).is_multiple_of(11) { seed * 1000 + k } else { 0 }).collect()
    }

    #[test]
    fn a_tree_that_grows_wider_keeps_its_rows_and_the_shapes_made_before() {
        for narrow in [true, false] {
            grows_wider(narrow);
        }
    }

    fn grows_wider(narrow: bool) {
        let tree = shared(if narrow { 3 } else { 20 }, |_| true);
        let rows: Vec<_> = (0..40).map(|seed| if narrow { vec![seed; 1 + seed as usize % 3] } else { row(seed, 20 + seed as usize % 11) }).collect();
        let (kept, late) = rows.split_at(20);
        let roots: Vec<u32> = kept.iter().map(|r| tree.add(r).unwrap()).collect();
        // One of a row that is kept, which has all its numbers, and one of a row that is new.
        let mut room = Shapes::default();
        let before: Vec<_> = kept.iter().chain(late).map(|r| tree.read().shape(r, None, &mut room).unwrap()).collect();
        let wide = row(3, 200);
        assert!(tree.add(&wide).is_none());
        let (roots, index) = tree.widen(wide.len(), &roots).unwrap();
        assert!((0..roots.len()).all(|id| index.find(roots[id], &roots) == Some(id)));
        let wide_root = tree.add(&wide).unwrap();
        assert_eq!(tree.read().read(wide_root).unwrap().prints(), super::prints(&wide));
        assert_eq!(tree.read().read(wide_root).unwrap().words(), wide);
        for (at, (r, (shape, prints))) in rows.iter().zip(before).enumerate() {
            let root = tree.finish(shape, &mut room).unwrap();
            let (now, same) = tree.read().shape(r, None, &mut room).unwrap();
            assert_eq!((now.root(), same), (Some(root), prints), "{at}");
            assert!(roots.get(at).is_none_or(|&kept| kept == root), "{at}");
            assert_eq!(tree.read().read(root).unwrap().words(), r);
            assert_eq!(tree.read().read(root).unwrap().prints(), prints);
        }
    }

    #[test]
    fn equal_rows_have_equal_roots_and_read_back() {
        let tree = shared(100, |_| true);
        let mut roots = Vec::new();
        for seed in 0..50 {
            let r = row(seed, 100 - (seed as usize % 3));
            let mut room = Shapes::default();
            let (shape, prints) = tree.read().shape(&r, None, &mut room).unwrap();
            assert_eq!(prints, super::prints(&r));
            let root = tree.finish(shape, &mut room).unwrap();
            assert_eq!(tree.read().read(root).unwrap().words(), r);
            roots.push(root);
        }
        for seed in 0..50 {
            let r = row(seed, 100 - (seed as usize % 3));
            let mut room = Shapes::default();
            let (shape, _) = tree.read().shape(&r, None, &mut room).unwrap();
            assert_eq!((shape.root(), room.end()), (Some(roots[seed as usize]), (0, 0)), "a kept row is found whole");
        }
        let mut sorted = roots.clone();
        sorted.sort();
        sorted.dedup();
        assert_eq!(sorted.len(), roots.len());
    }

    #[test]
    fn a_step_from_a_kept_state_is_shaped_like_one_from_scratch() {
        let tree = shared(200, |_| true);
        let first = row(3, 200);
        let (root, prints) = (tree.add(&first).unwrap(), super::prints(&first));
        let mut room = Shapes::default();
        let read = tree.read().read(root).unwrap();
        let mut next = first.clone();
        next[17] = 99;
        next[150] = 0;
        next.push(5);
        let (incremental, at) = tree.read().shape(&next, Some((&read, prints)), &mut room).unwrap();
        let (whole, from_scratch) = tree.read().shape(&next, None, &mut room).unwrap();
        assert_eq!(at, from_scratch);
        assert_eq!(at, super::prints(&next));
        let a = tree.finish(incremental, &mut room).unwrap();
        let b = tree.finish(whole, &mut room).unwrap();
        assert_eq!(a, b);
        assert_eq!(tree.read().read(a).unwrap().words(), next);
        assert!(tree.add(&vec![1; 1000]).is_none(), "too wide for this tree");
        let mut wide = first.clone();
        wide.extend([7; 40]);
        let root = tree.add(&wide).unwrap();
        assert_eq!(tree.read().read(root).unwrap().words(), wide);
    }

    #[test]
    fn no_room_means_no_root() {
        let tree = shared(10, |_| false);
        assert_eq!(tree.add(&[1, 2, 3]), None);
    }

    #[test]
    fn a_thread_that_reads_while_the_tree_grows_finds_only_what_is_kept() {
        let tree = shared(20, |_| true);
        let rows: Vec<_> = (0..20_000u64).map(|k| (0..20).map(|j| k * j % 97 + (k >> j)).collect::<Vec<u64>>()).collect();
        let roots: Vec<u32> = std::thread::scope(|scope| {
            for part in 0..3 {
                let (tree, rows) = (&tree, &rows);
                scope.spawn(move || {
                    for r in rows.iter().skip(part).step_by(3) {
                        let kept = tree.read();
                        let (shape, prints) = kept.shape(r, None, &mut Shapes::default()).unwrap();
                        assert_eq!(prints, super::prints(r));
                        assert!(shape.root().is_none_or(|root| kept.read(root).unwrap().words() == r));
                    }
                });
            }
            rows.iter().map(|r| tree.add(r).unwrap()).collect()
        });
        // The same numbers as with one thread, and as many roots as rows that differ.
        let alone = shared(20, |_| true);
        for (r, &root) in rows.iter().zip(&roots) {
            assert_eq!(alone.add(r), Some(root));
            assert_eq!(tree.read().read(root).unwrap().words(), r);
        }
    }

    #[test]
    fn a_root_rises_with_the_tree() {
        let tree = shared(20, |_| true);
        let root = tree.add(&row(5, 20)).unwrap();
        let had = tree.read().leaves();
        let (roots, _) = tree.widen(200, &[root]).unwrap();
        assert_eq!(tree.read().risen(root, had), Some(roots[0]));
        assert_eq!(tree.read().risen(roots[0], tree.read().leaves()), Some(roots[0]));
    }
}
