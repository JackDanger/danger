// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A list that is added to through a shared reference.
//!
//! The scope checker holds a file's tokens and its tree shared for as long as it runs. A term that
//! a plug-in finds inside a raw body (`crate::plugin`) is lexed and parsed only then, and what comes
//! of it has to live as long as the file's own and be found by number. So both stores keep one of
//! these: nothing in it moves once it is in, any item is reached in constant time, and it is safe
//! Rust.

use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

/// Items in the order they were added. Block `k` has room for `2^k` of them and is made when the
/// first of them comes, as the table of blocks is: most lists stay empty.
///
/// Two threads that add at once each get a place of their own, but an item then counts before it
/// can be read. So a thread that needs its item's number takes it from [`Appended::numbered`], not from `len`.
pub(crate) struct Appended<T> {
    blocks: OnceLock<Box<Blocks<T>>>,
    len: AtomicUsize,
}

type Blocks<T> = [OnceLock<Box<[OnceLock<T>]>>; 32];

/// The block that item `i` stands in, and where in it.
fn place(i: usize) -> (usize, usize) {
    let block = (i + 1).ilog2() as usize;
    (block, i + 1 - (1 << block))
}

impl<T> Default for Appended<T> {
    fn default() -> Appended<T> {
        Appended {
            blocks: Default::default(),
            len: AtomicUsize::new(0),
        }
    }
}

impl<T> Appended<T> {
    pub(crate) fn len(&self) -> usize {
        self.len.load(Ordering::Acquire)
    }

    pub(crate) fn push(&self, item: T) -> &T {
        // (the place is taken first, so that no two items are given one)
        let (block, k) = place(self.len.fetch_add(1, Ordering::AcqRel));
        let slots = self.blocks.get_or_init(Default::default)[block].get_or_init(|| {
            let empty = std::iter::repeat_with(OnceLock::new);
            empty.take(1 << block).collect()
        });
        slots[k].get_or_init(|| item)
    }

    /// [`Appended::push`], which says the item's number.
    pub(crate) fn numbered(&self, item: T) -> usize {
        let n = self.len.fetch_add(1, Ordering::AcqRel);
        let (block, k) = place(n);
        let slots = self.blocks.get_or_init(Default::default)[block].get_or_init(|| {
            let empty = std::iter::repeat_with(OnceLock::new);
            empty.take(1 << block).collect()
        });
        slots[k].get_or_init(|| item);
        n
    }

    pub(crate) fn get(&self, i: usize) -> Option<&T> {
        let (block, k) = place(i);
        self.blocks.get()?.get(block)?.get()?[k].get()
    }

    pub(crate) fn last(&self) -> Option<&T> {
        self.get(self.len().checked_sub(1)?)
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &T> {
        (0..self.len()).map_while(|i| self.get(i))
    }

    /// Everything, in order; the list is left empty.
    pub(crate) fn take(&mut self) -> Vec<T> {
        let mut all = Vec::with_capacity(*self.len.get_mut());
        for block in self.blocks.take().into_iter().flat_map(|blocks| *blocks) {
            let slots = block.into_inner().map_or(Vec::new(), Vec::from);
            all.extend(slots.into_iter().filter_map(OnceLock::into_inner));
        }
        *self.len.get_mut() = 0;
        all
    }
}

impl<T: Clone> Clone for Appended<T> {
    fn clone(&self) -> Appended<T> {
        let copy = Appended::default();
        for item in self.iter() {
            copy.push(item.clone());
        }
        copy
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for Appended<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::Appended;

    #[test]
    fn what_is_added_stays_where_it_is_and_is_found_by_number() {
        let mut list = Appended::default();
        assert_eq!((list.len(), list.last(), list.get(0)), (0, None, None));
        let first: &String = list.push("0".to_string());
        for i in 1..1000 {
            assert_eq!(list.push(i.to_string()), &i.to_string());
            assert_eq!(list.len(), i + 1);
        }
        assert!(std::ptr::eq(first, list.get(0).expect("the first")));
        assert_eq!(list.last().map(String::as_str), Some("999"));
        assert_eq!(list.get(1000), None);
        let all: Vec<String> = (0..1000).map(|i| i.to_string()).collect();
        assert!(list.iter().eq(&all));
        assert!(list.clone().iter().eq(&all));
        assert_eq!(format!("{list:?}"), format!("{all:?}"));
        assert_eq!(list.take(), all);
        assert_eq!((list.len(), list.get(0)), (0, None));
        assert_eq!(list.push("again".to_string()), "again");
    }
}
