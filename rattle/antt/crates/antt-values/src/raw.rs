// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The one file with `unsafe`: memory that is mapped and committed as it is needed, a machine kept with what it borrows, and a
//! borrow that is lent to it for a call.

use crate::globals::Globals;
use crate::limit::{Limit, limit, stack_address};
use crate::machine::{Machine, Memory};
use std::cell::Cell;
use std::ops::Range;
use std::rc::Rc;
use std::sync::atomic::Ordering::{Relaxed, Release};
use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize};
use std::sync::{Arc, Mutex};

/// The bytes that the process may map: of address space, or of data if that is less.
pub fn address_space() -> usize {
    let most = [libc::RLIMIT_AS, libc::RLIMIT_DATA].map(|of| {
        let mut limit = libc::rlimit {
            rlim_cur: 0,
            rlim_max: 0,
        };
        // SAFETY: it writes to `limit` alone.
        unsafe { libc::getrlimit(of, &mut limit) };
        limit.rlim_cur as usize
    });
    most[0].min(most[1])
}

/// Whether the process may map less than 64 TiB.
fn is_short() -> bool {
    (address_space() as u64) < 1 << 46
}

/// One of 2,048 addresses that lie 32 GiB apart. None at 32 bits.
fn roomy(k: usize) -> Option<usize> {
    usize::try_from((1u64 << 45) + ((k as u64 % 2048) << 35)).ok()
}

/// What Linux alone offers: a mapping at one address or none, pages that read as zero once they are given back, and
/// pages asked for ahead.
#[cfg(all(target_os = "linux", not(antt_any_unix)))]
mod os {
    pub const THERE: i32 = libc::MAP_FIXED_NOREPLACE;
    pub const ZEROED: Option<i32> = Some(libc::MADV_DONTNEED);
    pub const AHEAD: Option<i32> = Some(libc::MADV_POPULATE_WRITE);
}

#[cfg(not(all(target_os = "linux", not(antt_any_unix))))]
mod os {
    pub const THERE: i32 = 0;
    pub const ZEROED: Option<i32> = None;
    pub const AHEAD: Option<i32> = None;
}

/// Zeroed address space for `len` values of `T`, if there is so much.
fn reserve<T>(len: usize) -> Option<*mut T> {
    map(0, len.checked_mul(size_of::<T>())?).map(<*mut u8>::cast)
}

/// The same in bytes, at the address `at` and nowhere else, unless that is 0.
fn map(at: usize, bytes: usize) -> Option<*mut u8> {
    let there = if at == 0 { 0 } else { os::THERE };
    let flags = libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_NORESERVE | there;
    let hint = std::ptr::without_provenance_mut(at);
    // SAFETY: a fresh anonymous mapping aliases nothing, and this one replaces none.
    let p = unsafe {
        libc::mmap(
            hint,
            bytes,
            libc::PROT_READ | libc::PROT_WRITE,
            flags,
            -1,
            0,
        )
    };
    if p != libc::MAP_FAILED && at != 0 && p != hint {
        // SAFETY: it was made just now, by a system that took the address for a hint.
        unsafe { libc::munmap(p, bytes) };
        return None;
    }
    (p != libc::MAP_FAILED).then_some(p.cast())
}

/// What threads write, on cache lines of its own.
#[derive(Default)]
#[repr(align(128))]
pub struct Apart<T>(pub T);

/// An array of `u32` that threads extend, each through a [`Chunk`] of its own. A word is written before anyone else
/// learns its place, and not again unless no one else has, or it is a cell, which is used atomically.
pub struct Words {
    base: *mut u32,
    /// A power of two, less one. So many words are mapped, and as many again, or `LONGEST` if that is less.
    mask: AtomicUsize,
    /// to how many it may grow
    most: usize,
    /// low places lie below this
    low: usize,
    /// the first place that no chunk holds, in the low part and above
    next: Apart<[AtomicUsize; 2]>,
    /// the words that were asked for in the low part
    asked: Apart<AtomicUsize>,
    growing: Apart<Mutex<()>>,
}

// SAFETY: chunks are disjoint, a place is handed to others only after its run was written, and cells are atomic.
unsafe impl Sync for Words {}
// SAFETY: it owns its mapping.
unsafe impl Send for Words {}

/// A part of [`Words`] that one thread may write.
#[derive(Default)]
pub struct Chunk {
    first: usize,
    next: usize,
    end: usize,
}

impl Chunk {
    #[inline(always)]
    pub fn room(&self) -> usize {
        self.end - self.next
    }

    pub fn taken(&self) -> usize {
        self.next - self.first
    }

    /// All its places.
    pub fn places(&self) -> Range<usize> {
        self.first..self.end
    }
}

/// The longest run.
pub const LONGEST: usize = 1 << 23;
const CHUNK: usize = 1 << 16;
const FEW: usize = 1 << 19;

/// The bytes that are mapped for so many words.
fn mapped(len: usize) -> usize {
    4 * (len + len.min(LONGEST))
}

impl Words {
    /// At most `most` words, a power of two. Unless address space is free, they begin as a few, at an address with
    /// much room behind it, and more are mapped there on need.
    pub fn new(most: usize) -> Words {
        let fits = |k: u32| Some((most >> k, most >> k, map(0, mapped(most >> k))?));
        let short = is_short() && most > FEW;
        let (len, most, base) = (short
            .then(|| Some((FEW, most, map_few(mapped(FEW))?)))
            .flatten())
        .or_else(|| (2 * u32::from(short)..=(most / FEW.min(most)).ilog2()).find_map(fits))
        .unwrap_or_else(|| limit(Limit::Memory));
        let low = (len / 4).min(1 << 26);
        Words {
            base: base.cast(),
            mask: AtomicUsize::new(len - 1),
            most,
            low,
            next: Apart([AtomicUsize::new(low), AtomicUsize::new(8)]),
            asked: Apart::default(),
            growing: Apart::default(),
        }
    }

    /// Whether the places below `end` are there.
    fn reach(&self, end: usize) -> bool {
        let _alone = self.growing.0.lock();
        let (len, wider) = (self.mask.load(Relaxed) + 1, end.next_power_of_two());
        if len < wider {
            let from = self.base.addr() + mapped(len);
            if wider > self.most || map(from, mapped(wider) - mapped(len)).is_none() {
                return false;
            }
            self.mask.store(wider - 1, Release);
        }
        true
    }

    /// Room for `need` words or more; `low`: beside the other lists, while there is room.
    pub fn chunk(&self, low: bool, need: usize) -> Option<Chunk> {
        let size = need.max(if low { 1 << 10 } else { CHUNK });
        let low = low && self.asked.0.fetch_add(size, Relaxed) + size < self.low / 2;
        // (a request that is refused moves `next` too, which must not wrap at 32 bits)
        if self.next.0[usize::from(low)].load(Relaxed) > self.most {
            return None;
        }
        let next = self.next.0[usize::from(low)].fetch_add(size, Relaxed);
        let end = next + size;
        let there = if low {
            end <= self.low
        } else {
            self.reach(end)
        };
        there.then_some(Chunk {
            first: next,
            next,
            end,
        })
    }

    /// All that was written into the chunk is taken back, and the pages past so many words are given back.
    pub fn take_back(&self, chunk: &mut Chunk, kept: usize) {
        assert!(chunk.end <= self.mask() + 1);
        let at = |place: usize| self.base.addr() + 4 * place;
        if chunk.next > chunk.first + kept {
            give_back(self.base, pages(at(chunk.first + kept), at(chunk.next)));
        }
        chunk.next = chunk.first;
    }

    /// How many words there may be.
    pub fn most(&self) -> usize {
        self.most
    }

    /// Writes two runs past the first `skip` free words, which stay free until `take`. What it gives is to be dropped before the
    /// next `lay` on this chunk, unless `take` has taken those words: term.rs alone calls it, once for the node in hand.
    #[inline(always)]
    pub fn lay(&self, c: &Chunk, skip: usize, front: &[u32], rest: &[u32]) -> &[u32] {
        let (at, len) = (c.next + skip, front.len() + rest.len());
        assert!(skip + len <= c.room() && c.end <= self.mask() + 1);
        // SAFETY: the words lie in this thread's chunk, past all that anybody reads.
        unsafe {
            (front.iter().zip(at..)).for_each(|(&word, k)| self.base.add(k).write(word));
            (rest.iter().zip(at + front.len()..)).for_each(|(&w, k)| self.base.add(k).write(w));
            std::slice::from_raw_parts(self.base.add(at), len)
        }
    }

    /// Writes `head`, takes it with the `laid` words behind it, and gives its place.
    #[inline(always)]
    pub fn take<const N: usize>(&self, c: &mut Chunk, head: [u32; N], laid: usize) -> u32 {
        let at = c.next;
        assert!(N + laid <= c.room() && c.end <= self.mask() + 1);
        c.next = at + N + laid;
        // SAFETY: the words lie in this thread's chunk, and nobody has their place yet.
        unsafe { self.base.add(at).cast::<[u32; N]>().write(head) };
        at as u32
    }

    #[inline(always)]
    fn mask(&self) -> usize {
        self.mask.load(Relaxed)
    }

    /// A word that is read and written through this alone, once it has been taken.
    #[inline(always)]
    pub fn cell(&self, at: usize) -> &AtomicU32 {
        // SAFETY: it is mapped and aligned, and no run that is handed out holds it.
        unsafe { AtomicU32::from_ptr(self.base.add(at & self.mask())) }
    }

    #[inline(always)]
    pub fn three(&self, at: usize) -> [u32; 3] {
        // SAFETY: as in `get`.
        unsafe { self.base.add(at & self.mask()).cast::<[u32; 3]>().read() }
    }

    /// The `len` words from place `at` on.
    #[inline(always)]
    pub fn get(&self, at: usize, len: usize) -> &[u32] {
        let mask = self.mask();
        // SAFETY: every such range is mapped, and is not written while a node in it is in use.
        unsafe { std::slice::from_raw_parts(self.base.add(at & mask), (len % LONGEST) & mask) }
    }

    #[inline(always)]
    pub fn word(&self, at: usize) -> u32 {
        // SAFETY: as in `get`.
        unsafe { self.base.add(at & self.mask()).read() }
    }
}

impl Drop for Words {
    fn drop(&mut self) {
        // SAFETY: the mapping is this value's own, and no borrow of it is left.
        unsafe { libc::munmap(self.base.cast(), mapped(self.mask() + 1)) };
    }
}

/// An address with much room behind it, at which so many bytes are mapped, if address space is not free.
fn map_few(bytes: usize) -> Option<*mut u8> {
    let first = (stack_address() >> 20) * 61;
    let few = |k: usize| map(roomy(first + k)?, bytes);
    is_short().then(|| (0..2048).find_map(few))?
}

/// Words for one thread at a time, zero at first; a power of two of them, and how many they may come to.
pub struct Cells(*mut Cell<u64>, Cell<usize>, usize);

// SAFETY: it owns its mapping, and a `Room` cannot leave the thread that borrows it.
unsafe impl Send for Cells {}

/// A borrow of them, in which a place is cut to their number.
#[derive(Clone, Copy)]
pub struct Room<'h>(&'h [Cell<u64>]);

impl Cells {
    /// All at once where address space is free; else a few, and more on need.
    pub fn new(few: usize, most: usize) -> Option<Cells> {
        assert!(few.is_power_of_two() && most.is_power_of_two() && most as u64 <= 1 << 32);
        let some = map_few(8 * few).map(|base| Cells(base.cast(), few.into(), most));
        let all = |len| reserve(len).map(|base| Cells(base, len.into(), len));
        some.or_else(|| all(most)).or_else(|| all(few))
    }

    pub fn room(&self) -> Room<'_> {
        // SAFETY: the mapping lives as long as `self`, and all zeros is a value.
        Room(unsafe { std::slice::from_raw_parts(self.0, self.1.get()) })
    }

    /// Room for so many, if it is to be had.
    pub fn wider(&self, need: usize) -> Option<Room<'_>> {
        let (len, wider) = (self.1.get(), need.next_power_of_two());
        if len < wider {
            (wider <= self.2).then(|| map(self.0.addr() + 8 * len, 8 * (wider - len)))??;
            self.1.set(wider);
        }
        Some(self.room())
    }
}

impl<'h> Room<'h> {
    #[inline(always)]
    pub fn at(self, place: usize) -> &'h Cell<u64> {
        // SAFETY: the length is a power of two, so the place is cut to less than it.
        unsafe { self.0.get_unchecked(place & self.0.len().wrapping_sub(1)) }
    }

    #[inline(always)]
    pub fn all(self) -> &'h [Cell<u64>] {
        self.0
    }
}

/// The whole pages between two addresses.
fn pages(from: usize, to: usize) -> Range<usize> {
    // SAFETY: it reads a number.
    let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
    from.next_multiple_of(page).min(to)..(to / page * page).max(from.next_multiple_of(page).min(to))
}

/// Whether these pages of the memory to which `among` points were given back. On Linux they then read as zero; elsewhere only if they
/// were zero before.
fn give_back<T>(among: *const T, pages: Range<usize>) -> bool {
    let (from, how) = (
        among.with_addr(pages.start).cast_mut().cast(),
        os::ZEROED.unwrap_or(libc::MADV_FREE),
    );
    // SAFETY: each caller names memory that it alone holds and may set to zero.
    pages.is_empty() || unsafe { libc::madvise(from, pages.len(), how) } == 0
}

/// Asks for the pages at once, which are about to be written. (An older system refuses, and nothing is lost.)
pub fn commit(words: &[Cell<u64>]) {
    let all = words.as_ptr_range();
    let whole = pages(all.start.addr(), all.end.addr());
    let from = all.start.with_addr(whole.start).cast_mut().cast();
    if let Some(how) = os::AHEAD {
        // SAFETY: it changes no content.
        unsafe { libc::madvise(from, whole.len(), how) };
    }
}

/// Sets the words to zero, and gives their whole pages back.
pub fn release(words: &[Cell<u64>]) {
    if words.is_empty() {
        return;
    }
    let all = words.as_ptr_range();
    let whole = pages(all.start.addr(), all.end.addr());
    let [from, to] = [whole.start, whole.end].map(|at| (at - all.start.addr()) / 8);
    if os::ZEROED.is_none() {
        words[from..to].iter().for_each(|w| w.set(0));
    }
    let gone = if give_back(all.start, whole) {
        to
    } else {
        from
    };
    words[..from]
        .iter()
        .chain(&words[gone..])
        .for_each(|w| w.set(0));
}

impl Drop for Cells {
    fn drop(&mut self) {
        // SAFETY: the mapping is this value's own, and no borrow of it is left.
        unsafe { libc::munmap(self.0.cast(), self.1.get() * 8) };
    }
}

/// A zeroed table whose pages are committed as they are touched.
pub struct Table<T>(*mut T, usize);

// SAFETY: it holds atomics.
unsafe impl<T: Atomic> Sync for Table<T> {}
// SAFETY: it owns its mapping.
unsafe impl<T: Atomic> Send for Table<T> {}

/// # Safety
/// All zeros is a value of the type, which threads may share.
pub unsafe trait Atomic {}
// SAFETY: it is so.
unsafe impl Atomic for AtomicU64 {}

pub fn zeroed<T: Atomic>(len: usize) -> Option<Table<T>> {
    reserve(len).map(|base| Table(base, len))
}

impl<T: Atomic> std::ops::Deref for Table<T> {
    type Target = [T];
    #[inline(always)]
    fn deref(&self) -> &[T] {
        // SAFETY: the mapping lives as long as `self`, and all zeros is such a value.
        unsafe { std::slice::from_raw_parts(self.0, self.1) }
    }
}

impl<T> Drop for Table<T> {
    fn drop(&mut self) {
        // SAFETY: the mapping is this value's own, and no borrow of it is left.
        unsafe { libc::munmap(self.0.cast(), self.1 * size_of::<T>()) };
    }
}

/// Words read as a type that is one word.
///
/// # Safety
/// The type is `repr(transparent)` over `u32`.
pub unsafe trait Word: Copy {}
// SAFETY: `ids!` makes it so.
unsafe impl Word for crate::term::Tm {}
// SAFETY: the same.
unsafe impl Word for crate::term::Name {}
// SAFETY: the same.
unsafe impl Word for crate::term::Level {}

#[inline(always)]
pub fn words_as<T: Word>(w: &[u32]) -> &[T] {
    // SAFETY: the layouts are the same.
    unsafe { std::slice::from_raw_parts(w.as_ptr().cast(), w.len()) }
}

#[inline(always)]
pub fn as_words<T: Word>(w: &[T]) -> &[u32] {
    // SAFETY: the layouts are the same.
    unsafe { std::slice::from_raw_parts(w.as_ptr().cast(), w.len()) }
}

/// A machine, kept together with what it borrows, which is dropped after it.
pub struct Tied(
    Box<Machine<'static>>,
    // (the machine keeps a borrow of it, which the move of a `Box` would end)
    #[expect(dead_code)] Rc<Memory>,
    #[expect(dead_code)] Arc<Globals>,
);

// SAFETY: the machine and the memory, which it alone borrows, move together; the tables are `Sync`. No clone of an `Rc` that
// they hold outlives a call of `with` outside them: those that are handed out stay in this crate, on the stack.
unsafe impl Send for Tied {}

impl Tied {
    /// None: the address space is not to be had.
    pub fn new(g: Arc<Globals>, less: u32) -> Option<Tied> {
        let memory = Rc::new(Memory::new(less)?);
        // SAFETY: neither moves, both outlive the machine, and no borrow of them leaves `with`.
        let machine = unsafe { Machine::new(&*Arc::as_ptr(&g), &*Rc::as_ptr(&memory)) };
        Some(Tied(Box::new(machine), memory, g))
    }

    pub fn with<R>(&mut self, f: impl for<'a> FnOnce(&mut Machine<'a>) -> R) -> R {
        f(&mut self.0)
    }
}

/// A borrow that is handed to a value which lives longer, for the time of one call.
#[derive(Default)]
pub struct Lent(Option<*const (dyn crate::need::Source + 'static)>);

impl Lent {
    /// `slot` finds the place in `on`, which holds the borrow while `work` runs and no longer.
    pub fn lend<On, T>(
        on: &mut On,
        slot: fn(&mut On) -> &mut Lent,
        it: &dyn crate::need::Source,
        work: impl FnOnce(&mut On) -> T,
    ) -> T {
        struct Back<'a, On>(&'a mut On, fn(&mut On) -> &mut Lent);
        impl<On> Drop for Back<'_, On> {
            fn drop(&mut self) {
                self.1(self.0).0 = None;
            }
        }
        // SAFETY: only the lifetime changes, and `Back` takes the pointer away before the borrow ends.
        slot(on).0 = Some(unsafe {
            std::mem::transmute::<
                *const (dyn crate::need::Source + '_),
                *const (dyn crate::need::Source + 'static),
            >(it)
        });
        let back = Back(on, slot);
        work(back.0)
    }

    /// What `with` makes of the borrow and of what holds it. Nothing that the borrow lends gets out.
    pub fn with<On, T: 'static>(
        on: &mut On,
        slot: fn(&mut On) -> &mut Lent,
        with: impl FnOnce(&mut On, &dyn crate::need::Source) -> T,
    ) -> T {
        let it = slot(on).0.expect("a task has a source");
        // SAFETY: the pointer is there only while `lend` holds the borrow, and that call is below this one.
        with(on, unsafe { &*it })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    #[test]
    fn a_chunk_is_written_within_its_room_alone() {
        let words = Words::new(1 << 20);
        let [mut c, other] = [0; 2].map(|_| words.chunk(false, 8).expect("room"));
        assert!(c.places().end <= other.places().start);
        let room = c.room();
        assert_eq!(words.lay(&c, 1, &[5], &[6, 7]), [5, 6, 7]);
        let at = words.take(&mut c, [4], 3) as usize;
        assert_eq!(words.get(at, 4), [4, 5, 6, 7]);
        let past = |work: &mut dyn FnMut()| catch_unwind(AssertUnwindSafe(work)).is_err();
        assert!(past(&mut || _ = words.lay(&c, room - 4, &[1], &[])));
        assert!(past(&mut || _ = words.take(&mut c, [1], room - 4)));
        words.take_back(&mut c, 0);
        assert_eq!(c.room(), room);
    }

    #[test]
    fn no_chunk_lies_past_the_last_word_and_any_place_may_be_read() {
        let words = Words::new(1 << 20);
        assert!(words.chunk(false, (1 << 20) + 1).is_none());
        for at in [(1 << 20) - 1, 1 << 20, u32::MAX as usize, usize::MAX] {
            assert_eq!((words.word(at), words.three(at)), (0, [0; 3]));
            assert!(words.get(at, usize::MAX).iter().all(|&w| w == 0));
        }
    }

    #[test]
    fn cells_cut_a_place_to_their_number_and_are_released_to_zero() {
        let cells = Cells::new(1 << 12, 1 << 14).expect("room");
        assert!(cells.wider((1 << 14) + 1).is_none());
        let room = cells.wider(1 << 14).expect("room");
        room.at(usize::MAX).set(3);
        assert_eq!(room.at((1 << 14) - 1).get(), 3);
        room.all().iter().for_each(|w| w.set(1));
        release(&room.all()[3..5000]);
        let zero = |k: usize| room.at(k).get() == 0;
        assert!((0..1 << 14).all(|k| zero(k) == (3..5000).contains(&k)));
    }
}
