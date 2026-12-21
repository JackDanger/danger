// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tables that several threads fill and read at once, with no lock: cells by number, each written once.

use crate::appended::Appended;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, OnceLock};

const LEAF: usize = 1 << 10;
const SHELF: usize = 1 << 10;
const TOP: usize = 1 << 12;
type Cells<T> = OnceLock<Box<[T]>>;

fn cells<T: Default>(n: usize) -> Box<[T]> {
    std::iter::repeat_with(T::default).take(n).collect()
}

/// A cell for every number. Room is made for 1,024 of them when the first is written.
pub(crate) struct Sparse<T>(Cells<Cells<Cells<T>>>);

impl<T> Default for Sparse<T> {
    fn default() -> Sparse<T> {
        Sparse(OnceLock::new())
    }
}

impl<T: Default> Sparse<T> {
    #[inline]
    pub(crate) fn get(&self, n: u32) -> Option<&T> {
        let n = n as usize;
        Some(&self.0.get()?[n / LEAF / SHELF].get()?[n / LEAF % SHELF].get()?[n % LEAF])
    }

    pub(crate) fn at(&self, n: u32) -> &T {
        let n = n as usize;
        let shelf = &self.0.get_or_init(|| cells(TOP))[n / LEAF / SHELF];
        let leaf = &shelf.get_or_init(|| cells(SHELF))[n / LEAF % SHELF];
        &leaf.get_or_init(|| cells(LEAF))[n % LEAF]
    }
}

/// A table from numbers to numbers.
#[derive(Default)]
pub(crate) struct Numbers(Sparse<AtomicU32>);

impl Numbers {
    #[inline]
    pub(crate) fn get(&self, n: u32) -> Option<u32> {
        self.0.get(n)?.load(Ordering::Acquire).checked_sub(1)
    }

    pub(crate) fn set(&self, n: u32, to: u32) {
        self.0.at(n).store(to + 1, Ordering::Release);
    }

    /// The first one stays.
    pub(crate) fn set_if_none(&self, n: u32, to: u32) {
        _ = (self.0.at(n)).compare_exchange(0, to + 1, Ordering::AcqRel, Ordering::Acquire);
    }
}

/// The first id of a part is a multiple of this.
pub(crate) const STEP: u32 = 64;

/// The parts of a table of rows that have been set aside for all threads, each a run of ids.
pub(crate) struct Parts<T> {
    by_id: Sparse<OnceLock<Arc<T>>>,
    in_order: Appended<Arc<T>>,
    one_adds: std::sync::Mutex<()>,
}

impl<T> Default for Parts<T> {
    fn default() -> Parts<T> {
        Parts {
            by_id: Sparse::default(),
            in_order: Appended::default(),
            one_adds: Default::default(),
        }
    }
}

impl<T> Parts<T> {
    pub(crate) fn add(&self, ids: std::ops::Range<u32>, part: &Arc<T>) {
        assert_eq!(ids.start % STEP, 0);
        for step in ids.start / STEP..ids.end.div_ceil(STEP) {
            assert!(self.by_id.at(step).set(Arc::clone(part)).is_ok());
        }
        let _alone = self.one_adds.lock().expect("no panic under this lock");
        self.in_order.push(Arc::clone(part));
    }

    /// The part whose run can hold `id`.
    #[inline]
    pub(crate) fn with(&self, id: u32) -> Option<&T> {
        self.by_id.get(id / STEP)?.get().map(|it| &**it)
    }

    /// How many there are. (One counts before it can be read.)
    pub(crate) fn len(&self) -> usize {
        self.in_order.len()
    }

    /// Those from the `n`th on, in the order in which they were set aside.
    pub(crate) fn from(&self, n: usize) -> impl Iterator<Item = &T> {
        (n..).map_while(|n| self.in_order.get(n)).map(|it| &**it)
    }
}

impl<T> std::fmt::Debug for Parts<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} part(s)", self.in_order.len())
    }
}
