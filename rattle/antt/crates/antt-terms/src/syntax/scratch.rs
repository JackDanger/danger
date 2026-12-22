// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Scratch tables, whose ids are never issued twice.
//!
//! An id below [`SCRATCH`] is FINAL: it is a position in the session's shared tables, which no
//! public call leaves shorter than it found them. An id from [`SCRATCH`] up is a SCRATCH id: it names a row of one arena's
//! own table ([`Tab`]) until that arena drops its scratch, whole, and nothing ever after. The ids of
//! one kind come from one counter in the session's shared arena, which never goes back below an id
//! that has been issued, so no two arenas over one session, at one time or at different times, issue
//! the same scratch id. A hand (`Globals::hand`) is another session in this: it has counters of its own.
//!
//! Nobody knows when an arena starts how many ids it will use, and several arenas may draw at once
//! (the workers of a parallel load). So an arena draws EXTENTS: a stretch of ids, 64 at first.
//! When the stretch is used up it is lengthened in place if the counter still stands at its end;
//! otherwise a new one is drawn, twice as long up to a bound (or, after a drop that left the arena no ids, twice what was dropped). When the scratch is dropped, the ids of the newest
//! extent that were not issued are given back, again if the counter still stands at its end, and else kept for the arena's next rows. An
//! arena that draws alone therefore has ONE extent and wastes no id, and the row of an id is one
//! subtraction. Arenas that really interleave have a handful of extents each.

use std::cell::{Cell, RefCell};
use std::sync::atomic::{AtomicU32, Ordering};

/// The first scratch id. (The shared tables hold fewer entries: `SharedTerms::reserve`.)
pub const SCRATCH: u32 = 1 << 30;

/// How many ids an arena's first extent of a table holds. Small, because an arena that interleaves
/// with others loses what it drew and did not issue.
const FIRST_EXTENT: u32 = 1 << 6;

/// How many ids are drawn at once at most, unless one run needs more: an arena that is dropped can lose that many.
const LONGEST_EXTENT: u32 = 1 << 21;

/// A table with room for more entries than this gives memory back when it is emptied, down to room
/// for a quarter as many. So nearly every task finds its room in place, and touches no fresh pages.
/// The price: an idle arena can keep room for this many rows of each table, 10 MiB for nodes.
const KEPT_CAPACITY: usize = 1 << 19;

/// The counter has no `n` ids left.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Spent;

/// An extent that is no longer the newest, cut down to the ids it issued: ids `first .. first + len`
/// name rows `at .. at + len`.
#[derive(Clone, Copy, Debug)]
struct Older {
    first: u32,
    at: u32,
    len: u32,
}

/// One scratch table of one arena: its rows, and which scratch ids name them.
#[derive(Debug)]
pub(super) struct Tab<T> {
    /// Every row, in the order they were added, whatever extent their ids are of. (ONE vector, so that
    /// a read has one place where it loads a row, with the row's number coming from the newest extent
    /// or, by a call, from an older one. A term node is 20 bytes: were a row itself to come from two
    /// places, or out of a call, every read would copy its whole node through a slot on the stack,
    /// where now the compiler loads just the fields the caller uses.)
    rows: RefCell<Vec<T>>,
    /// The newest extent: its first id, the row that id names, how many of its ids are issued (as
    /// many as there are rows from `at` on), and how many it holds, issued or not.
    first: Cell<u32>,
    at: Cell<u32>,
    issued: Cell<u32>,
    room: Cell<u32>,
    /// How long the last extent was when it was drawn; after a clear that left the table no ids, at most the rows that were dropped. So extents grow
    /// with the ids that are issued, not with the number of draws, and a table that is dropped loses at most about twice what it issued, or one first extent.
    drew: Cell<u32>,
    /// The extents before it, oldest first.
    older: RefCell<Vec<Older>>,
}

impl<T> Default for Tab<T> {
    fn default() -> Tab<T> {
        Tab {
            rows: RefCell::new(Vec::new()),
            first: Cell::new(SCRATCH),
            at: Cell::new(0),
            issued: Cell::new(0),
            room: Cell::new(0),
            drew: Cell::new(0),
            older: RefCell::new(Vec::new()),
        }
    }
}

impl<T> Tab<T> {
    /// How many rows the table has.
    pub(super) fn len(&self) -> usize {
        self.rows.borrow().len()
    }

    #[cfg(test)]
    pub(super) fn is_empty(&self) -> bool {
        self.rows.borrow().is_empty()
    }

    /// Which row `id` names (rows are numbered in the order they were added), if this table issued
    /// `id` and has not been emptied since.
    #[inline(always)]
    pub(super) fn row(&self, id: u32) -> Option<usize> {
        let k = id.wrapping_sub(self.first.get());
        if k < self.issued.get() {
            Some((self.at.get() + k) as usize)
        } else {
            self.row_in_an_older_extent(id)
        }
    }

    #[cold]
    #[inline(never)]
    fn row_in_an_older_extent(&self, id: u32) -> Option<usize> {
        let older = self.older.borrow();
        // (first ids rise: the last extent that starts at or below the id)
        let e = older[..older.partition_point(|e| e.first <= id)].last()?;
        (id - e.first < e.len).then(|| (e.at + (id - e.first)) as usize)
    }

    /// Whether ids `start .. start + n` name `n` rows in a row. (A run is interned by one call, in one
    /// extent, so its first and last ids decide. An empty run names nothing and is always there.)
    pub(super) fn holds_run(&self, start: u32, n: u32) -> bool {
        n == 0
            || match (
                self.row(start),
                start.checked_add(n - 1).and_then(|end| self.row(end)),
            ) {
                (Some(a), Some(b)) => b - a == (n - 1) as usize,
                _ => false,
            }
    }

    /// `f` on the row `id` names; `None` if it names none.
    #[inline(always)]
    pub(super) fn with<R>(&self, id: u32, f: impl FnOnce(&T) -> R) -> Option<R> {
        self.row(id).map(|k| f(&self.rows.borrow()[k]))
    }

    /// The id the next row gets, unless a new extent has to be drawn for it (an extent is drawn now if
    /// the table has none, so that the answer stands). Every id this table has issued is below it, and
    /// every id it issues later, until it is emptied, is at or above it.
    #[inline]
    pub(super) fn next_id(&self, ids: &AtomicU32) -> Result<u32, Spent> {
        if self.room.get() == 0 {
            self.make_room(1, ids)?;
        }
        Ok(self.first.get() + self.issued.get())
    }

    /// Make the newest extent hold `n` ids that are not issued yet, which it does not now.
    #[cold]
    #[inline(never)]
    fn make_room(&self, n: u32, ids: &AtomicU32) -> Result<(), Spent> {
        let len = u32::try_from(self.rows.borrow().len()).map_err(|_| Spent)?;
        let (first, room, used) = (self.first.get(), self.room.get(), self.issued.get());
        assert!(n > room - used, "called only when there is no room");
        let short = n - (room - used);
        let more = short.max(room.clamp(FIRST_EXTENT, LONGEST_EXTENT));
        // lengthen it in place, if nobody has drawn since
        if room > 0 {
            let end = first + room;
            // (near the top of the id space, take what is needed and no more)
            for more in [more, short] {
                if let Some(new_end) = end.checked_add(more)
                    && (ids.compare_exchange(end, new_end, Ordering::Relaxed, Ordering::Relaxed))
                        .is_ok()
                {
                    self.room.set(room + more);
                    return Ok(());
                }
            }
        }
        // a new extent, twice `drew`; the old one's ids that were not issued, fewer than `n`, are lost
        let fresh = n.max((self.drew.get() * 2).clamp(FIRST_EXTENT, LONGEST_EXTENT));
        let drawn = [fresh, n].into_iter().find_map(|want| {
            (ids.try_update(Ordering::Relaxed, Ordering::Relaxed, |c| {
                c.checked_add(want)
            }))
            .ok()
            .map(|first| (first, want))
        });
        let Some((new_first, want)) = drawn else {
            return Err(Spent);
        };
        if used > 0 {
            self.older.borrow_mut().push(Older {
                first,
                at: self.at.get(),
                len: used,
            });
        }
        self.first.set(new_first);
        self.at.set(len);
        self.issued.set(0);
        self.room.set(want);
        self.drew.set(want.min(LONGEST_EXTENT));
        Ok(())
    }

    /// Append `x`; its id.
    #[inline]
    pub(super) fn push(&self, x: T, ids: &AtomicU32) -> Result<u32, Spent> {
        if self.issued.get() == self.room.get() {
            self.make_room(1, ids)?;
        }
        let used = self.issued.get();
        crate::store::table::push_growing(&mut self.rows.borrow_mut(), x);
        self.issued.set(used + 1);
        Ok(self.first.get() + used)
    }

    /// Drop every row. The ids issued are never issued again, by this table or another. The ids of
    /// the newest extent that were not issued go back to the counter if nobody has drawn since, and else are this table's next.
    pub(super) fn clear(&self, ids: &AtomicU32) {
        let mut rows = self.rows.borrow_mut();
        let (first, order) = (self.first.get(), Ordering::Relaxed);
        let (next, end) = (first + self.issued.get(), first + self.room.get());
        let back = next == end || ids.compare_exchange(end, next, order, order).is_ok();
        if back {
            (self.drew).set(self.drew.get().min(rows.len() as u32));
        }
        rows.clear();
        if rows.capacity() > KEPT_CAPACITY {
            rows.shrink_to(KEPT_CAPACITY / 4);
        }
        self.older.borrow_mut().clear();
        self.first.set(next);
        self.at.set(0);
        self.issued.set(0);
        self.room.set(if back { 0 } else { end - next });
    }
}

impl<T: Copy> Tab<T> {
    /// The row `id` names.
    #[inline(always)]
    pub(super) fn get(&self, id: u32) -> Option<T> {
        self.row(id).map(|k| self.rows.borrow()[k])
    }

    /// Append `xs` under consecutive ids; the first of them.
    pub(super) fn extend(&self, xs: &[T], ids: &AtomicU32) -> Result<u32, Spent> {
        let n = u32::try_from(xs.len()).map_err(|_| Spent)?;
        if n > self.room.get() - self.issued.get() {
            self.make_room(n, ids)?;
        }
        let used = self.issued.get();
        let mut rows = self.rows.borrow_mut();
        if rows.capacity() - rows.len() < xs.len() {
            // (a growth the allocator refuses ends the task in words, as `push`'s does)
            crate::store::table::reserve_more(&mut rows, xs.len());
        }
        rows.extend_from_slice(xs);
        self.issued.set(used + n);
        Ok(self.first.get() + used)
    }

    /// Rows `start .. start + n` by id, copied out; `None` unless [`Tab::holds_run`].
    pub(super) fn run(&self, start: u32, n: u32) -> Option<Vec<T>> {
        if n == 0 {
            return Some(Vec::new());
        }
        if !self.holds_run(start, n) {
            return None;
        }
        let a = self.row(start)?;
        Some(self.rows.borrow()[a..a + n as usize].to_vec())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn counter() -> AtomicU32 {
        AtomicU32::new(SCRATCH)
    }

    /// Alone, a table has one extent, whatever it holds, and gives back what it did not issue.
    #[test]
    fn a_table_that_draws_alone_wastes_no_id() {
        let (ids, t) = (counter(), Tab::<u32>::default());
        for k in 0..100_000u32 {
            assert_eq!(t.push(k, &ids), Ok(SCRATCH + k));
        }
        assert!(t.older.borrow().is_empty());
        assert_eq!(t.get(SCRATCH + 77_777), Some(77_777));
        assert_eq!(t.get(SCRATCH + 100_000), None, "reserved, not issued");
        t.clear(&ids);
        assert_eq!(ids.load(Ordering::Relaxed), SCRATCH + 100_000);
    }

    /// An id of a table that has been emptied names nothing, in that table or in any other over the
    /// same counter, though the rows lie where the old ones lay.
    #[test]
    fn an_id_is_issued_once() {
        let (ids, t, u) = (counter(), Tab::<u32>::default(), Tab::<u32>::default());
        let a = t.push(1, &ids).unwrap();
        t.clear(&ids);
        let b = t.push(2, &ids).unwrap();
        let c = u.push(3, &ids).unwrap();
        assert!(a < b && b < c);
        assert_eq!((t.get(a), t.get(b), t.get(c)), (None, Some(2), None));
        assert_eq!((u.get(a), u.get(b), u.get(c)), (None, None, Some(3)));
        assert_eq!(t.get(0), None, "a final id");
        assert_eq!(t.get(u32::MAX), None);
    }

    /// Two tables that draw in turn: every id names its own row in its own table and nothing in the
    /// other, across extents; ids rise with time in each.
    #[test]
    fn tables_that_interleave_have_disjoint_extents() {
        let (ids, t, u) = (counter(), Tab::<u32>::default(), Tab::<u32>::default());
        let (mut ts, mut us) = (Vec::new(), Vec::new());
        for k in 0..20_000u32 {
            ts.push(t.push(k, &ids).unwrap());
            if k % 3 == 0 {
                us.push(u.push(k, &ids).unwrap());
            }
        }
        assert!(!t.older.borrow().is_empty() && !u.older.borrow().is_empty());
        assert!(ts.windows(2).all(|w| w[0] < w[1]) && us.windows(2).all(|w| w[0] < w[1]));
        for (k, &id) in ts.iter().enumerate() {
            assert_eq!((t.get(id), u.get(id)), (Some(k as u32), None));
            assert_eq!(t.row(id), Some(k));
        }
        for (k, &id) in us.iter().enumerate() {
            assert_eq!((u.get(id), t.get(id)), (Some(3 * k as u32), None));
        }
        // an id between two extents of one table (the other's, or lost) names nothing
        let gap = t.older.borrow()[0];
        assert_eq!(t.get(gap.first + gap.len), None);
    }

    /// What a table could not give back it issues next, so tables that are emptied often lose no id while they live.
    #[test]
    fn tables_that_interleave_keep_what_they_drew() {
        let (ids, t, u) = (counter(), Tab::<u32>::default(), Tab::<u32>::default());
        let mut last = 0;
        for round in 0..20_000u32 {
            for k in 0..300 {
                let (a, b) = (t.push(k, &ids).unwrap(), u.push(k, &ids).unwrap());
                assert!(a > last && t.get(b).is_none() && u.get(a).is_none());
                last = a;
            }
            t.clear(&ids);
            assert_eq!(t.get(last), None, "round {round}");
            u.clear(&ids);
        }
        let drawn = ids.load(Ordering::Relaxed) - SCRATCH;
        assert!(drawn <= 12_000_000 + 2 * LONGEST_EXTENT, "{drawn}");
    }

    /// A table that is emptied often with few rows draws short extents, so it loses few ids when it is dropped after another has drawn.
    #[test]
    fn a_table_loses_ids_by_what_it_issued() {
        let ids = counter();
        for _ in 0..2_000 {
            let t = Tab::<u32>::default();
            for _ in 0..30 {
                (0..100).for_each(|k| _ = t.push(k, &ids).unwrap());
                t.clear(&ids);
            }
            t.push(0, &ids).unwrap();
            Tab::default().push(0, &ids).unwrap();
            t.clear(&ids);
        }
        // (what was issued, the last extent of each, and the other's first)
        let drawn = ids.load(Ordering::Relaxed) - SCRATCH;
        assert_eq!(drawn, 2_000 * (30 * 100 + 200 + FIRST_EXTENT));
    }

    /// A table that draws alone lengthens its extent by a bounded stretch, or by what a run needs.
    #[test]
    fn an_extent_is_lengthened_by_a_bounded_stretch() {
        let (ids, t) = (counter(), Tab::<u8>::default());
        let (most, drawn) = (LONGEST_EXTENT, || ids.load(Ordering::Relaxed) - SCRATCH);
        t.push(0, &ids).unwrap();
        t.extend(&vec![0; 3 * most as usize], &ids).unwrap();
        assert_eq!(drawn(), 3 * most + 1);
        t.push(0, &ids).unwrap();
        assert_eq!(drawn(), 4 * most + 1);
    }

    /// A run lies in one extent, whatever has to be drawn for it.
    #[test]
    fn a_run_has_consecutive_ids() {
        let (ids, t, u) = (counter(), Tab::<u32>::default(), Tab::<u32>::default());
        let a = t.extend(&[1, 2, 3], &ids).unwrap();
        u.push(0, &ids).unwrap(); // t's extent can no longer be lengthened
        let long: Vec<u32> = (0..5_000).collect();
        let b = t.extend(&long, &ids).unwrap();
        assert_eq!(t.run(a, 3), Some(vec![1, 2, 3]));
        assert_eq!(t.run(b, 5_000), Some(long));
        assert_eq!(t.run(a, 4), None, "past the ids the first extent issued");
        assert_eq!(t.run(b + 1, 5_000), None);
        assert_eq!(t.run(a, 0), Some(vec![]));
        assert!(t.holds_run(u32::MAX, 0) && !t.holds_run(u32::MAX, 2));
    }

    /// At the top of the id space a table takes what is left, then is refused, and what it holds
    /// stays readable.
    #[test]
    fn the_ids_run_out_in_words_not_by_wrapping() {
        let (ids, t) = (AtomicU32::new(u32::MAX - 5), Tab::<u32>::default());
        let got: Vec<u32> = (0..5).map(|k| t.push(k, &ids).unwrap()).collect();
        assert_eq!(got, (u32::MAX - 5..u32::MAX).collect::<Vec<_>>());
        assert_eq!(t.push(5, &ids), Err(Spent));
        assert_eq!(t.extend(&[6, 7], &ids), Err(Spent));
        assert_eq!(t.get(u32::MAX - 1), Some(4));
    }

    /// Many threads, each filling and emptying its own table: no id is ever issued twice.
    #[test]
    fn threads_never_share_an_id() {
        let ids = counter();
        let all: Vec<Vec<u32>> = std::thread::scope(|s| {
            let hs: Vec<_> = (0..8)
                .map(|w| {
                    let ids = &ids;
                    s.spawn(move || {
                        let (t, mut mine) = (Tab::<u32>::default(), Vec::new());
                        for round in 0..40u32 {
                            for k in 0..(200 + 37 * w + round) {
                                let id = t.push(k, ids).unwrap();
                                assert_eq!(t.get(id), Some(k));
                                mine.push(id);
                            }
                            t.clear(ids);
                        }
                        mine
                    })
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let mut flat: Vec<u32> = all.into_iter().flatten().collect();
        let n = flat.len();
        flat.sort_unstable();
        flat.dedup();
        assert_eq!(flat.len(), n);
    }
}
