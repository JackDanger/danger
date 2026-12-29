//! Every state kept, as a tree of shared blocks (the collapse compression of SPIN and LTSmin).
//!
//! A row of words is cut into blocks of [`LEAF`] words, and the blocks are the leaves of a complete
//! binary tree. Each distinct block is kept once, and so is each distinct pair of children: a node
//! is the pair of its children's numbers. Two states are the same exactly when their roots are,
//! since a number names one block or one pair and nothing else. A step changes few blocks, so a new
//! state adds a node or two to the ones it shares with all the others, where a row of its own takes
//! hundreds of bytes.
//!
//! Only the explorer's thread adds blocks and nodes. While it waits, the threads that expand states
//! look up what their steps' trees already have ([`Tree::shape`]); the explorer then adds what is
//! missing ([`Tree::finish`]), in the order of the search, so the numbers do not depend on the
//! threads.

/// The words of a leaf.
pub(super) const LEAF: usize = 4;

/// No number: missing from the tree so far.
const NONE: u32 = u32::MAX;

/// How many words a chunk of [`Chunks`] holds: 8 MiB, a whole number of leaves.
const CHUNK: usize = 1 << 20;

/// Words kept in chunks that never move, so that adding to them never copies what is there or asks
/// for as much room again.
struct Chunks {
    chunks: Vec<Vec<u64>>,
    len: usize,
}

impl Chunks {
    fn new() -> Self {
        Chunks { chunks: Vec::new(), len: 0 }
    }

    fn len(&self) -> usize {
        self.len
    }

    /// The `n` words from `at`, where `n` divides `CHUNK` and `at` is a multiple of it.
    #[inline]
    fn get(&self, at: usize, n: usize) -> Option<&[u64]> {
        self.chunks.get(at / CHUNK)?.get(at % CHUNK..at % CHUNK + n)
    }

    /// Adds `words`, which do not cross a chunk's end; false when there is no room.
    fn push(&mut self, words: &[u64], may_take: fn(u64) -> bool) -> bool {
        if self.len.is_multiple_of(CHUNK) {
            let mut chunk = Vec::new();
            if !may_take(CHUNK as u64 * 8) || chunk.try_reserve_exact(CHUNK).is_err() || self.chunks.try_reserve(1).is_err() {
                return false;
            }
            self.chunks.push(chunk);
        }
        self.chunks.last_mut().expect("a chunk with room").extend_from_slice(words);
        self.len += words.len();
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

    /// Adds a number that `find` did not find, if there is room.
    fn add(&mut self, hash: u64, number: u32, may_take: fn(u64) -> bool) -> bool {
        self.shards[Self::shard(hash)].add(hash, number, may_take)
    }

    fn bytes(&self) -> usize {
        self.shards.iter().map(|shard| shard.slots.capacity() * 8).sum()
    }
}

/// A part of a table. A slot holds the number plus one in its low half and the hash's high half, its
/// tag, above it; zero is empty. The tag also says where in the part a number goes, so a part grows
/// from its slots alone, in one pass that reads no block or node, and need not double to do it.
struct Shard {
    slots: Vec<u64>,
    len: usize,
}

impl Shard {
    fn new() -> Self {
        Shard { slots: vec![0; 64], len: 0 }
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
            let slot = self.slots[at];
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

    /// Adds a number that `find` did not find, if there is room.
    fn add(&mut self, hash: u64, number: u32, may_take: fn(u64) -> bool) -> bool {
        if (self.len + 1) * 4 > self.slots.len() * 3 && !self.grow(may_take) {
            return false;
        }
        self.put((hash >> 32) << 32 | (number as u64 + 1));
        self.len += 1;
        true
    }

    #[inline]
    fn put(&mut self, slot: u64) {
        let mut at = self.start(slot >> 32);
        while self.slots[at] != 0 {
            at = self.after(at);
        }
        self.slots[at] = slot;
    }

    /// Doubles a small part, and makes a large one a quarter larger.
    fn grow(&mut self, may_take: fn(u64) -> bool) -> bool {
        let had = self.slots.len();
        let size = if had < 4096 { had * 2 } else { had + had / 4 };
        let mut slots = Vec::new();
        if size > u32::MAX as usize || !may_take((size - had) as u64 * 8) || slots.try_reserve_exact(size).is_err() {
            return false;
        }
        slots.resize(size, 0);
        let old = std::mem::replace(&mut self.slots, slots);
        old.into_iter().filter(|&slot| slot != 0).for_each(|slot| self.put(slot));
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
fn hash_pair(left: u32, right: u32) -> u64 {
    mix(((left as u64) << 32 | right as u64) ^ 0x5851_f42d_4c95_7f2d)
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

/// A step's tree as far as it is already kept: the number of each leaf and node, from the leaves up
/// to the root, which is last, and `NONE` where the tree does not have it yet.
pub(crate) struct Shape {
    /// The leaves that the tree did not have, as their place and words.
    blocks: Vec<(u32, [u64; LEAF])>,
    numbers: Vec<u32>,
}

impl Shape {
    /// The root, when the tree already has every node of it.
    pub fn root(&self) -> Option<u32> {
        let root = *self.numbers.last()?;
        (root != NONE).then_some(root)
    }
}

/// A state's tree, as the numbers of its leaves and nodes in the order of [`Shape`], and its row with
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
        self.table.add(mix(root as u64), number, may_take)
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

    #[inline]
    fn block(&self, number: u32) -> &[u64] {
        self.blocks.get(number as usize * LEAF, LEAF).expect("a kept block")
    }

    #[inline]
    fn node(&self, number: u32) -> Option<u64> {
        Some(self.nodes.get(number as usize, 1)?[0])
    }

    #[inline]
    fn find_block(&self, block: &[u64], hash: u64) -> Option<u32> {
        self.block_table.find(hash, |n| self.block(n) == block)
    }

    #[inline]
    fn find_node(&self, left: u32, right: u32) -> Option<u32> {
        let pair = (left as u64) << 32 | right as u64;
        self.node_table.find(hash_pair(left, right), |n| self.node(n) == Some(pair))
    }

    fn add_block(&mut self, block: &[u64]) -> Option<u32> {
        if let Some(found) = self.find_block(block, hash_block(block)) {
            return Some(found);
        }
        let number = u32::try_from(self.blocks.len() / LEAF).ok().filter(|&n| n != NONE)?;
        // Kept before the table names it, so that it never names a missing block.
        if !self.blocks.push(block, self.may_take) {
            return None;
        }
        if !self.block_table.add(hash_block(block), number, self.may_take) {
            return None;
        }
        Some(number)
    }

    fn add_node(&mut self, left: u32, right: u32) -> Option<u32> {
        if let Some(found) = self.find_node(left, right) {
            return Some(found);
        }
        let number = u32::try_from(self.nodes.len()).ok().filter(|&n| n != NONE)?;
        if !self.nodes.push(&[(left as u64) << 32 | right as u64], self.may_take) {
            return None;
        }
        if !self.node_table.add(hash_pair(left, right), number, self.may_take) {
            return None;
        }
        Some(number)
    }

    pub fn may_take(&self) -> fn(u64) -> bool {
        self.may_take
    }

    /// Makes the tree wide enough for a row of `width` words, and gives the new root of each state
    /// in `roots`: a pair of its old one and a tree of zeros, once for each doubling, with their
    /// index. None, with the tree as wide as before, when there is no room.
    pub fn widen(&mut self, width: usize, roots: &[u32]) -> Option<(Vec<u32>, Index)> {
        let mut all = Vec::new();
        all.try_reserve_exact(roots.len()).ok()?;
        all.extend_from_slice(roots);
        let mut leaves = self.leaves;
        while leaves * LEAF - 1 < width {
            let zeros = self.zeros(leaves)?;
            for root in &mut all {
                *root = self.add_node(*root, zeros)?;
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

    /// The root of a tree of `leaves` leaves of zeros.
    fn zeros(&mut self, leaves: usize) -> Option<u32> {
        let mut number = self.add_block(&[0; LEAF])?;
        for _ in 0..leaves.ilog2() {
            number = self.add_node(number, number)?;
        }
        Some(number)
    }

    /// A shape that was made before the tree grew wider, as it is now.
    fn widened(&mut self, shape: Shape) -> Option<Shape> {
        let mut had = shape.numbers.len().div_ceil(2);
        let Shape { blocks, mut numbers } = shape;
        while had < self.leaves {
            let (mut wider, mut below, mut width) = (Vec::with_capacity(4 * had - 1), 0, had);
            while width > 0 {
                wider.extend_from_slice(&numbers[below..below + width]);
                let zeros = self.zeros(had / width)?;
                wider.extend(std::iter::repeat_n(zeros, width));
                below += width;
                width /= 2;
            }
            wider.push(NONE);
            numbers = wider;
            had *= 2;
        }
        Some(Shape { blocks, numbers })
    }

    /// What the tree has of `row`'s, and its fingerprints. With `from`, the tree of the state the
    /// step left and its fingerprints, only the blocks that changed are looked up, and the nodes
    /// above them.
    pub fn shape(&self, row: &[u64], from: Option<(&Read, (u64, u64))>) -> Option<(Shape, (u64, u64))> {
        if row.len() > self.capacity() {
            return None;
        }
        let mut blocks = Vec::new();
        let mut numbers = Vec::with_capacity(2 * self.leaves - 1);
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
                    blocks.push((at as u32, block.try_into().unwrap()));
                }
            }
        }
        let (mut below, mut width) = (0, self.leaves);
        while width > 1 {
            for j in 0..width / 2 {
                let (left, right) = (numbers[below + 2 * j], numbers[below + 2 * j + 1]);
                let here = below + width + j;
                let number = if left == NONE || right == NONE {
                    NONE
                } else if let Some(old) = old.filter(|old| old.numbers[below + 2 * j] == left && old.numbers[below + 2 * j + 1] == right) {
                    old.numbers[here]
                } else {
                    self.find_node(left, right).unwrap_or(NONE)
                };
                numbers.push(number);
            }
            below += width;
            width /= 2;
        }
        Some((Shape { blocks, numbers }, prints))
    }

    /// Adds what `shape` lacks, and gives its root. None once there is no room.
    pub fn finish(&mut self, mut shape: Shape) -> Option<u32> {
        if shape.numbers.len() < 2 * self.leaves - 1 {
            shape = self.widened(shape)?;
        }
        if let Some(root) = shape.root() {
            return Some(root);
        }
        for (at, block) in &shape.blocks {
            shape.numbers[*at as usize] = self.add_block(block)?;
        }
        let (mut below, mut width) = (0, self.leaves);
        while width > 1 {
            for j in 0..width / 2 {
                let here = below + width + j;
                if shape.numbers[here] == NONE {
                    shape.numbers[here] = self.add_node(shape.numbers[below + 2 * j], shape.numbers[below + 2 * j + 1])?;
                }
            }
            below += width;
            width /= 2;
        }
        shape.root()
    }

    /// The row whose root this is, with its tree.
    pub fn read(&self, root: u32) -> Option<Read> {
        let mut numbers = vec![NONE; 2 * self.leaves - 1];
        let last = numbers.len() - 1;
        numbers[last] = root;
        // From the root down: level by level, each node's children are just below it.
        let mut top = last;
        let mut width = 1;
        while width < self.leaves {
            let below = top - 2 * width;
            for j in 0..width {
                let number = numbers[top + j] as usize;
                let pair = self.node(number as u32)?;
                numbers[below + 2 * j] = (pair >> 32) as u32;
                numbers[below + 2 * j + 1] = pair as u32;
            }
            top = below;
            width *= 2;
        }
        let mut padded = Vec::with_capacity(self.leaves * LEAF);
        for &number in &numbers[..self.leaves] {
            padded.extend_from_slice(self.blocks.get(number as usize * LEAF, LEAF)?);
        }
        usize::try_from(padded[0]).ok().filter(|&n| n <= self.capacity())?;
        Some(Read { padded, numbers })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
        let mut tree = Tree::new(if narrow { 3 } else { 20 }, |_| true);
        let rows: Vec<_> = (0..40).map(|seed| if narrow { vec![seed; 1 + seed as usize % 3] } else { row(seed, 20 + seed as usize % 11) }).collect();
        let (kept, late) = rows.split_at(20);
        let roots: Vec<u32> = kept.iter().map(|r| { let shape = tree.shape(r, None).unwrap().0; tree.finish(shape).unwrap() }).collect();
        // One of a row that is kept, which has all its numbers, and one of a row that is new.
        let before: Vec<_> = kept.iter().chain(late).map(|r| tree.shape(r, None).unwrap()).collect();
        let wide = row(3, 200);
        assert!(tree.shape(&wide, None).is_none());
        let (roots, index) = tree.widen(wide.len(), &roots).unwrap();
        assert!((0..roots.len()).all(|id| index.find(roots[id], &roots) == Some(id)));
        let (shape, prints) = tree.shape(&wide, None).unwrap();
        assert_eq!(prints, super::prints(&wide));
        let wide_root = tree.finish(shape).unwrap();
        assert_eq!(tree.read(wide_root).unwrap().words(), wide);
        for (at, (r, (shape, prints))) in rows.iter().zip(before).enumerate() {
            let root = tree.finish(shape).unwrap();
            let (now, same) = tree.shape(r, None).unwrap();
            assert_eq!((now.root(), same), (Some(root), prints), "{at}");
            assert!(roots.get(at).is_none_or(|&kept| kept == root), "{at}");
            assert_eq!(tree.read(root).unwrap().words(), r);
            assert_eq!(tree.read(root).unwrap().prints(), prints);
        }
    }

    #[test]
    fn equal_rows_have_equal_roots_and_read_back() {
        let mut tree = Tree::new(100, |_| true);
        let mut roots = Vec::new();
        for seed in 0..50 {
            let r = row(seed, 100 - (seed as usize % 3));
            let (shape, prints) = tree.shape(&r, None).unwrap();
            assert_eq!(prints, super::prints(&r));
            let root = tree.finish(shape).unwrap();
            assert_eq!(tree.read(root).unwrap().words(), r);
            roots.push(root);
        }
        for seed in 0..50 {
            let r = row(seed, 100 - (seed as usize % 3));
            let (shape, _) = tree.shape(&r, None).unwrap();
            assert_eq!(shape.root(), Some(roots[seed as usize]), "a kept row is found whole");
        }
        let mut sorted = roots.clone();
        sorted.sort();
        sorted.dedup();
        assert_eq!(sorted.len(), roots.len());
    }

    #[test]
    fn a_step_from_a_kept_state_is_shaped_like_one_from_scratch() {
        let mut tree = Tree::new(200, |_| true);
        let first = row(3, 200);
        let (shape, prints) = tree.shape(&first, None).unwrap();
        let root = tree.finish(shape).unwrap();
        let read = tree.read(root).unwrap();
        let mut next = first.clone();
        next[17] = 99;
        next[150] = 0;
        next.push(5);
        let (incremental, at) = tree.shape(&next, Some((&read, prints))).unwrap();
        let (whole, from_scratch) = tree.shape(&next, None).unwrap();
        assert_eq!(at, from_scratch);
        assert_eq!(at, super::prints(&next));
        let a = tree.finish(incremental).unwrap();
        let b = tree.finish(whole).unwrap();
        assert_eq!(a, b);
        assert_eq!(tree.read(a).unwrap().words(), next);
        assert!(tree.shape(&vec![1; 1000], None).is_none(), "too wide for this tree");
        let mut wide = first.clone();
        wide.extend([7; 40]);
        let (shape, _) = tree.shape(&wide, None).unwrap();
        let root = tree.finish(shape).unwrap();
        assert_eq!(tree.read(root).unwrap().words(), wide);
    }

    #[test]
    fn no_room_means_no_root() {
        let mut tree = Tree::new(10, |_| false);
        let (shape, _) = tree.shape(&[1, 2, 3], None).unwrap();
        assert_eq!(tree.finish(shape), None);
    }
}
