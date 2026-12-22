// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A persistent vector. A clone copies a short spine (one pointer per `CHUNK` entries) and
//! shares the chunks; a `push` or `set` after a clone copies at most one chunk. It only grows:
//! there is no removal, so equal contents always have equal chunks (the derived `==` relies on it).

use std::rc::Rc;

/// Entries per chunk.
const CHUNK: usize = 64;

/// A vector of `T` whose clones share storage (see the module comment).
#[derive(Clone, PartialEq, Eq)]
pub struct PVec<T> {
    /// chunks of exactly `CHUNK` entries, except the last, which has between 1 and `CHUNK`
    chunks: Vec<Rc<Vec<T>>>,
    len: usize,
}

impl<T> Default for PVec<T> {
    fn default() -> Self {
        PVec {
            chunks: Vec::new(),
            len: 0,
        }
    }
}

impl<T> PVec<T> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn get(&self, i: usize) -> Option<&T> {
        self.chunks.get(i / CHUNK)?.get(i % CHUNK)
    }

    pub fn iter(&self) -> impl Iterator<Item = &T> + '_ {
        self.chunks.iter().flat_map(|c| c.iter())
    }
}

impl<T: Clone> PVec<T> {
    /// Append `x`; its index is the length before.
    pub fn push(&mut self, x: T) {
        match self.chunks.last_mut() {
            Some(last) if last.len() < CHUNK => match Rc::get_mut(last) {
                Some(own) => own.push(x),
                // shared: one copy, with room to grow but never past a chunk
                None => {
                    let room = (last.len() + 1).next_power_of_two().min(CHUNK);
                    let mut copy = Vec::with_capacity(room);
                    copy.extend_from_slice(last);
                    copy.push(x);
                    *last = Rc::new(copy);
                }
            },
            _ => self.chunks.push(Rc::new(vec![x])),
        }
        self.len += 1;
    }

    /// Overwrite entry `i`.
    ///
    /// # Panics
    /// If `i` is not below the length.
    pub fn set(&mut self, i: usize, x: T) {
        assert!(i < self.len, "an index within the vector");
        Rc::make_mut(&mut self.chunks[i / CHUNK])[i % CHUNK] = x;
    }
}

impl<T> std::ops::Index<usize> for PVec<T> {
    type Output = T;
    fn index(&self, i: usize) -> &T {
        self.get(i).expect("an index within the vector")
    }
}

impl<T: Clone> FromIterator<T> for PVec<T> {
    fn from_iter<I: IntoIterator<Item = T>>(it: I) -> Self {
        let mut v = PVec::new();
        for x in it {
            v.push(x);
        }
        v
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for PVec<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn shared<T>(a: &PVec<T>, b: &PVec<T>) -> Vec<bool> {
        (a.chunks.iter().zip(&b.chunks))
            .map(|(x, y)| Rc::ptr_eq(x, y))
            .collect()
    }

    #[test]
    fn a_clone_shares_its_chunks_and_a_write_copies_one() {
        let mut a: PVec<u32> = (0..200).collect();
        assert_eq!(a.len(), 200);
        assert_eq!((a[0], a[199], a.get(200)), (0, 199, None));
        let b = a.clone();
        assert_eq!(shared(&a, &b), [true; 4]);
        a.set(70, 7);
        a.push(200);
        assert_eq!((b[70], b.len()), (70, 200));
        assert_eq!((a[70], a[200]), (7, 200));
        assert_eq!(shared(&a, &b), [true, false, true, false]);
        assert_eq!(
            b.iter().copied().collect::<Vec<_>>(),
            (0..200).collect::<Vec<_>>()
        );
        assert_eq!(format!("{:?}", (0..3).collect::<PVec<u8>>()), "[0, 1, 2]");
    }

    #[test]
    fn a_full_last_chunk_starts_a_new_one_and_stays_shared() {
        let a: PVec<u8> = (0..64).collect();
        assert_eq!(a.chunks.len(), 1);
        let mut b = a.clone();
        b.push(9);
        assert_eq!((b.chunks.len(), b[64]), (2, 9));
        assert_eq!(shared(&a, &b), [true]);
    }

    #[test]
    fn equality_is_of_the_entries_and_the_empty_vector_is_empty() {
        let e: PVec<u8> = PVec::new();
        assert!(e.is_empty() && e.get(0).is_none() && e.iter().next().is_none());
        let full: PVec<u8> = (0..128).collect();
        assert_eq!((full.get(127), full.get(128)), (Some(&127), None));
        // one built whole, one grown from a clone of a shorter one
        let whole: PVec<u32> = (0..130).collect();
        let mut grown: PVec<u32> = (0..100).collect::<PVec<u32>>().clone();
        for x in 100..130 {
            grown.push(x);
        }
        assert_eq!(whole, grown);
    }

    #[test]
    #[should_panic(expected = "an index within the vector")]
    fn writing_past_the_end_panics() {
        let mut a: PVec<u8> = (0..3).collect();
        a.set(3, 0);
    }
}
