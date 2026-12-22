// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A persistent map from a binder's id to what the context knows of it. A context is cloned at
//! every binder, so an insert copies one short path and shares the rest. It is a hash trie (32 ways
//! a level, a key stored at the first level where its path is its own) and not a vector: ids are
//! mostly byte offsets, sparse, and are not bound in rising order along a context: not for another
//! front end, and not for antt's own clauses. A key is
//! 64 bits wide, since a written binder's id and a generated one's are 32 each
//! (`BinderId::key`). It also holds a declaration's `where` functions, by the tokens of their names
//! (`lift::WhereFns`).

use std::rc::Rc;

const BITS: u32 = 5;
const MASK: u64 = (1 << BITS) - 1;

enum Node<T> {
    Leaf(u64, T),
    /// a bitmap of the ways taken, and their children in order of way
    Inner(u32, Box<[Rc<Node<T>>]>),
}

pub(super) struct IdMap<T> {
    root: Option<Rc<Root<T>>>,
}

/// The trie and how many inserts made it, in one allocation: the map stays one pointer wide.
struct Root<T> {
    inserts: u32,
    node: Node<T>,
}

impl<T> Clone for IdMap<T> {
    fn clone(&self) -> Self {
        IdMap {
            root: self.root.clone(),
        }
    }
}

impl<T> Default for IdMap<T> {
    fn default() -> Self {
        IdMap { root: None }
    }
}

/// Ids are byte offsets, which cluster; the trie wants its keys spread.
#[inline]
fn scatter(id: u64) -> u64 {
    let h = id.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    h ^ (h >> 32)
}

impl<T: Clone> IdMap<T> {
    pub(super) fn get(&self, id: u64) -> Option<T> {
        let key = scatter(id);
        let mut at = &self.root.as_ref()?.node;
        let mut shift = 0;
        loop {
            match at {
                Node::Leaf(k, t) => return (*k == key).then(|| t.clone()),
                Node::Inner(bitmap, kids) => {
                    let bit = 1u32 << ((key >> shift) & MASK);
                    if bitmap & bit == 0 {
                        return None;
                    }
                    at = &kids[(bitmap & (bit - 1)).count_ones() as usize];
                    shift += BITS;
                }
            }
        }
    }

    /// How many inserts made the map, overwrites counted.
    pub(super) fn inserts(&self) -> u32 {
        self.root.as_ref().map_or(0, |r| r.inserts)
    }

    /// Every value of the map, in no order.
    pub(super) fn values(&self) -> Vec<T> {
        fn go<T: Clone>(at: &Node<T>, out: &mut Vec<T>) {
            match at {
                Node::Leaf(_, t) => out.push(t.clone()),
                Node::Inner(_, kids) => kids.iter().for_each(|k| go(k, out)),
            }
        }
        let mut out = Vec::new();
        if let Some(r) = &self.root {
            go(&r.node, &mut out);
        }
        out
    }

    /// This map with `id` bound to `value` (over an earlier binding of `id`, if any).
    pub(super) fn insert(&self, id: u64, value: T) -> Self {
        fn two<T>(a: Node<T>, ka: u64, b: Node<T>, kb: u64, shift: u32) -> Node<T> {
            let (wa, wb) = ((ka >> shift) & MASK, (kb >> shift) & MASK);
            if wa == wb {
                // (the scatter is a bijection, so two ids' keys differ and part within 64 bits)
                let below = Rc::new(two(a, ka, b, kb, shift + BITS));
                return Node::Inner(1 << wa, vec![below].into_boxed_slice());
            }
            let (a, b) = (Rc::new(a), Rc::new(b));
            let kids = if wa < wb { vec![a, b] } else { vec![b, a] };
            Node::Inner((1 << wa) | (1 << wb), kids.into_boxed_slice())
        }
        fn go<T: Clone>(at: &Node<T>, key: u64, shift: u32, value: T) -> Node<T> {
            match at {
                Node::Leaf(k, _) if *k == key => Node::Leaf(key, value),
                Node::Leaf(k, t) => {
                    let old = Node::Leaf(*k, t.clone());
                    two(old, *k, Node::Leaf(key, value), key, shift)
                }
                Node::Inner(bitmap, kids) => {
                    let bit = 1u32 << ((key >> shift) & MASK);
                    let pos = (bitmap & (bit - 1)).count_ones() as usize;
                    let mut next: Vec<Rc<Node<T>>> = Vec::with_capacity(kids.len() + 1);
                    if bitmap & bit == 0 {
                        next.extend_from_slice(&kids[..pos]);
                        next.push(Rc::new(Node::Leaf(key, value)));
                        next.extend_from_slice(&kids[pos..]);
                        Node::Inner(bitmap | bit, next.into_boxed_slice())
                    } else {
                        next.extend_from_slice(kids);
                        next[pos] = Rc::new(go(&kids[pos], key, shift + BITS, value));
                        Node::Inner(*bitmap, next.into_boxed_slice())
                    }
                }
            }
        }
        let key = scatter(id);
        let node = match &self.root {
            None => Node::Leaf(key, value),
            Some(r) => go(&r.node, key, 0, value),
        };
        // (no overflow: an insert is a binder of a text or one lift of a function, and no run comes near 2^32 of them)
        let inserts = self.inserts() + 1;
        IdMap {
            root: Some(Rc::new(Root { inserts, node })),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::IdMap;

    /// The map answers what a hash map answers under random inserts, overwrites included, and an
    /// older version of it still answers what it answered (it is persistent).
    #[test]
    fn agrees_with_a_hash_map_and_keeps_its_older_versions() {
        let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
        let mut rnd = move |n: u32| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            ((seed >> 33) as u32) % n
        };
        let mut model = crate::hash::Map::new();
        let mut map: IdMap<u32> = IdMap::default();
        let mut kept = Vec::new();
        for step in 0..4000 {
            // (clustered keys, as byte offsets are, and now and then one far away, past 32 bits too)
            let id = if rnd(10) == 0 {
                u64::from(rnd(u32::MAX)) << 1 | u64::from(rnd(2))
            } else {
                u64::from(rnd(600) * 3)
            };
            let value = rnd(1_000_000);
            map = map.insert(id, value);
            model.insert(id, value);
            assert_eq!(map.inserts(), step + 1);
            if step % 500 == 0 {
                kept.push((map.clone(), model.clone()));
            }
            let probe = u64::from(rnd(2000));
            assert_eq!(map.get(probe), model.get(&probe).copied());
        }
        kept.push((map, model));
        for (map, model) in kept {
            for (id, value) in model.sorted() {
                assert_eq!(map.get(*id), Some(*value));
            }
        }
    }
}
