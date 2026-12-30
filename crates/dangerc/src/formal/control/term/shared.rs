//! Collections that only grow, whose copies share what was there before.
//!
//! What is new belongs to one copy, until [`Long::settle`] or [`Table::settle`] adds it to what
//! later copies share. Each entry moves there once, as long as no copy is left by then.

use std::collections::HashMap;
use std::hash::{BuildHasher, Hash};
use std::ops::Index;
use std::sync::Arc;

pub struct Long<V> {
    old: Arc<Vec<V>>,
    new: Vec<V>,
}

impl<V> Default for Long<V> {
    fn default() -> Self {
        Self { old: Arc::default(), new: Vec::new() }
    }
}

impl<V: Clone> Clone for Long<V> {
    fn clone(&self) -> Self {
        Self { old: self.old.clone(), new: self.new.clone() }
    }
}

impl<V> Index<usize> for Long<V> {
    type Output = V;

    fn index(&self, at: usize) -> &V {
        self.old.get(at).unwrap_or_else(|| &self.new[at - self.old.len()])
    }
}

impl<V> Long<V> {
    pub fn len(&self) -> usize {
        self.old.len() + self.new.len()
    }

    pub fn push(&mut self, value: V) {
        self.new.push(value);
    }

    pub fn iter(&self) -> impl Iterator<Item = &V> {
        self.old.iter().chain(&self.new)
    }

    /// Does nothing while another copy is in use.
    pub fn settle(&mut self) {
        if let Some(old) = Arc::get_mut(&mut self.old) {
            old.append(&mut self.new);
        }
    }

    /// Gives up what other copies have too.
    pub fn part(&mut self) {
        if Arc::strong_count(&self.old) > 1 {
            self.old = Arc::default();
        }
    }
}

impl<V: Clone> Long<V> {
    pub fn extend(&mut self, all: &[V]) {
        self.new.extend_from_slice(all);
    }

    /// `many` values from `from` on, which one [`Self::extend`] added.
    pub fn slice(&self, from: usize, many: usize) -> &[V] {
        match from.checked_sub(self.old.len()) {
            Some(at) => &self.new[at..at + many],
            None => &self.old[from..from + many],
        }
    }
}

pub struct Table<K, V, H> {
    old: Arc<HashMap<K, V, H>>,
    new: HashMap<K, V, H>,
}

impl<K, V, H: Default> Default for Table<K, V, H> {
    fn default() -> Self {
        Self { old: Arc::default(), new: HashMap::default() }
    }
}

impl<K: Clone, V: Clone, H: Clone> Clone for Table<K, V, H> {
    fn clone(&self) -> Self {
        Self { old: self.old.clone(), new: self.new.clone() }
    }
}

impl<K, V, H: Default> Table<K, V, H> {
    /// Gives up what other copies have too.
    pub fn part(&mut self) {
        if Arc::strong_count(&self.old) > 1 {
            self.old = Arc::default();
        }
    }
}

impl<K: Eq + Hash, V, H: BuildHasher + Default> Table<K, V, H> {
    pub fn get(&self, key: &K) -> Option<&V> {
        self.new.get(key).or_else(|| self.old.get(key))
    }

    pub fn insert(&mut self, key: K, value: V) {
        self.new.insert(key, value);
    }

    /// What this copy has beyond what it shares, in any order.
    pub fn news(&self) -> impl Iterator<Item = (&K, &V)> {
        self.new.iter()
    }

    /// Does nothing while another copy is in use.
    pub fn settle(&mut self) {
        if let Some(old) = Arc::get_mut(&mut self.old) {
            // Without room for all of them, those in the order of one table crowd at the front of the other.
            old.reserve(self.new.len());
            // A table that is only emptied keeps its places, and each copy would copy them.
            old.extend(std::mem::take(&mut self.new));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn copies_grow_apart_and_agree_on_what_was_there_before() {
        let (mut list, mut table) = (Long::default(), Table::<u32, u32, std::hash::RandomState>::default());
        for round in 0..4u32 {
            for k in 0..5 {
                list.push(round * 5 + k);
                table.insert(k, round);
                table.insert(100 + round, k);
            }
            list.settle();
            table.settle();
            let (mut other, mut seen) = (list.clone(), table.clone());
            assert!(other.new.is_empty() && seen.new.capacity() == 0, "a copy has nothing to copy");
            other.extend(&[1000, 1001]);
            seen.insert(0, 1000);
            let len = list.len();
            assert_eq!((other.len(), other[len + 1], other.slice(len, 2)), (len + 2, 1001, &[1000, 1001][..]));
            assert_eq!((other.slice(0, len), other[len - 1]), (&(0..len as u32).collect::<Vec<u32>>()[..], len as u32 - 1));
            assert_eq!((seen.get(&0), table.get(&0), seen.get(&1)), (Some(&1000), Some(&round), Some(&round)));
            list.settle();
            assert!(list.iter().copied().eq(0..len as u32));
        }
        let mut left = table.clone();
        left.insert(0, 7);
        left.part();
        table.insert(200, 1);
        table.settle();
        assert!(table.new.is_empty() && left.get(&0) == Some(&7), "a copy that gave up its part holds nothing back");
        let kept = list.clone();
        list.push(20);
        list.settle();
        assert_eq!((list.len(), list[20], kept.len()), (21, 20, 20), "a copy in use sees nothing new");
    }
}
