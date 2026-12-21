// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A B-tree's `try_put` runs out of memory at each request in turn, some of them in the middle of a chain of splits.

use core::alloc::{AllocError, Allocator};
use std::alloc::Heap;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

#[global_allocator]
static HEAP: Rationed = Rationed(Heap);

/// How many more requests it grants.
static RATION: AtomicUsize = AtomicUsize::new(usize::MAX);
static LIVE: AtomicUsize = AtomicUsize::new(0);
static REFUSED: AtomicUsize = AtomicUsize::new(0);

struct Rationed(Heap);

unsafe impl Allocator for Rationed {
    fn allocate(&self, size: usize, align: usize) -> Result<*mut u8, AllocError> {
        if RATION.load(Relaxed) == 0 {
            REFUSED.fetch_add(1, Relaxed);
            return Err(AllocError);
        }
        RATION.fetch_sub(1, Relaxed);
        LIVE.fetch_add(1, Relaxed);
        self.0.allocate(size, align)
    }

    unsafe fn deallocate(&self, block: *mut u8, size: usize, align: usize) {
        LIVE.fetch_sub(1, Relaxed);
        unsafe { self.0.deallocate(block, size, align) }
    }
}

fn rationed<T>(ration: usize, run: impl FnOnce() -> T) -> T {
    RATION.store(ration, Relaxed);
    let answer = run();
    RATION.store(usize::MAX, Relaxed);
    answer
}

type Map<const N: usize> = BTreeMap<u64, [u64; N]>;

/// It grants one more request at each try, until one splits a node. It returns how many did and were then refused.
fn put<const N: usize>(map: &mut Map<N>, expected: &Map<N>, key: u64) -> usize {
    let (mut ration, mut halfway) = (0, 0);
    loop {
        let live = LIVE.load(Relaxed);
        let Err(entry) = rationed(ration, || map.try_put(key, [key; N])) else {
            return halfway;
        };
        assert!(REFUSED.swap(0, Relaxed) == 1);
        assert!(entry == (key, [key; N]) && map.len() == expected.len() && !map.contains_key(&key));

        // Few insertions get this far, so these can read the whole map.
        if ration > 0 {
            assert!(map == expected);
        }
        if LIVE.load(Relaxed) > live {
            (ration, halfway) = (0, halfway + 1);
        } else {
            ration += 1;
        }
    }
}

/// There are enough keys for a split of the root, its child and a leaf.
fn fill<const N: usize>(key_at: impl Fn(u64) -> u64 + Drop) {
    let (mut map, mut expected) = (Map::<N>::new(), Map::<N>::new());
    let mut longest = 0;
    for step in 0..140_000 {
        let key = key_at(step);
        longest = put(&mut map, &expected, key).max(longest);
        expected.insert(key, [key; N]);
    }
    assert!(longest == 2 && map == expected);

    let key = key_at(7);
    assert!(rationed(0, || map.try_put(key, [0; N])) == Ok(Some([key; N])));
    while let Some(entry) = expected.pop_first() {
        assert!(map.remove_entry(&entry.0).unwrap().0 == entry.0);
    }
}

#[repr(align(64))]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Wide(u8);

fn main() {
    let live = LIVE.load(Relaxed);
    fill::<1>(|step| step);
    fill::<1>(|step| !step);
    fill::<5>(|step| step.wrapping_mul(0x9e37_79b9_7f4a_7c15));

    let mut set = BTreeSet::new();
    assert!(rationed(0, || set.try_put(Wide(1))) == Err(Wide(1)) && set.is_empty());
    assert!(rationed(1, || set.try_put(Wide(1))) == Ok(true));
    assert!(rationed(0, || set.try_put(Wide(1))) == Ok(false));
    drop(set);
    assert!(LIVE.load(Relaxed) == live);
}
