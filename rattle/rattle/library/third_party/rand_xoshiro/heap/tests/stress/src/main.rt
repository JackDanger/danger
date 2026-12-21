// Copyright 2018 Developers of the Rand project.
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// https://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.
// Modified by Anthropic, 2026-12-14

//! Reads "scenario seed threads rounds", for 1 to 16 threads, and prints `B` and the bytes that it allocated.
//! On a fault it aborts, after a letter and the block's address, size (`s`) and alignment (`a`): `A` if it
//! was misaligned, `O` if it was overwritten, and `N` if it was null or `F` if it wasn't, wrongly.
//! `measure.sh` runs it, and checks its peak memory.

use core::operations;
use std::thread_local::{self, ThreadLocal};
use std::vec::Zeroable;
use std::{alloc, io, thread};

const SLOTS: usize = 16384;
const RING: usize = 1024;
const MAX_THREADS: u64 = 16;
const MIB: usize = 1048576;

#[derive(Clone, Copy)]
struct Live {
    start: *mut u8,
    size: usize,
    align: usize,
    tag: u64,
}

struct Slot {
    lock: u32,
    live: Live,
}

#[derive(Clone, Copy)]
struct Table(*mut Slot);

unsafe impl Send for Table {}
unsafe impl Sync for Table {}

#[derive(Clone, Copy)]
struct Run {
    scenario: u64,
    seed: u64,
    threads: u64,
    rounds: u64,
    table: Table,
}

#[derive(Clone, Copy)]
struct State {
    random: u64,
    allocated: u64,
}

fn print(letter: u8, mut number: u64) {
    let mut text = [32u8; 24];
    text[0] = letter;
    text[23] = 10;
    let mut index = 22;
    loop {
        text[index] = 48 + (number % 10) as u8;
        number = number / 10;
        index -= 1;
        if number == 0 {
            break;
        }
    }
    let _ = io::write(1, &text);
}

fn fail(letter: u8, live: Live) -> ! {
    print(letter, live.start as usize as u64);
    print(115, live.size as u64);
    print(97, live.align as u64);
    abort()
}

fn read_number() -> u64 {
    let mut number = 0;
    let mut byte = [0u8; 1];
    while let Ok(1) = io::read(0, &mut byte) && byte[0] >= 48 {
        number = number * 10 + (byte[0] - 48) as u64;
    }
    number
}

fn next(state: &mut State) -> u64 {
    state.random = state.random.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let a = (state.random ^ (state.random >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let b = (a ^ (a >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    b ^ (b >> 31)
}

fn below(state: &mut State, limit: u64) -> usize {
    (next(state) % limit) as usize
}

/// With any alignment below, this is within the heap's limit.
fn any_size(state: &mut State) -> usize {
    let kind = below(state, 10000);
    if kind < 200 {
        0
    } else if kind < 7000 {
        below(state, 257)
    } else if kind < 9000 {
        below(state, 1100)
    } else if kind < 9800 {
        below(state, 9000)
    } else if kind < 9900 {
        // Around a power of two, where the bins change.
        (1024 << below(state, 8)) + below(state, 3) - 1
    } else {
        below(state, 196609)
    }
}

fn any_align(state: &mut State) -> usize {
    let kind = below(state, 1000);
    if kind < 850 {
        1 << below(state, 5)
    } else if kind < 995 {
        1 << below(state, 13)
    } else {
        1 << below(state, 17)
    }
}

fn byte_at(live: Live, index: usize) -> *mut u8 {
    unsafe { live.start.add(index) }
}

fn pattern(live: Live, index: usize) -> u8 {
    ((live.tag >> (index % 8 * 8)) % 256) as u8 ^ (index / 8 % 256) as u8
}

/// Only the ends of a long block are filled densely.
fn after(live: Live, index: usize) -> usize {
    if index < 64 || index + 64 > live.size {
        index + 1
    } else if index < 8192 || index + 1024 > live.size {
        index + 37
    } else {
        index + 509
    }
}

fn make(size: usize, align: usize, state: &mut State) -> Live {
    try_make(size, align, false, state)
}

fn try_make(size: usize, align: usize, may_fail: bool, state: &mut State) -> Live {
    let tag = next(state);
    let start = heap::allocate(size, align);
    let live = Live { start, size, align, tag };
    if start.is_null() {
        if !may_fail {
            fail(78, live);
        }
        return none();
    }
    state.allocated += size as u64;
    if start as usize % align != 0 {
        fail(65, live);
    }
    let mut index = 0;
    while index < size {
        unsafe { *byte_at(live, index) = pattern(live, index) };
        index = after(live, index);
    }
    live
}

fn release(live: Live) {
    if live.start.is_null() {
        return;
    }
    let mut index = 0;
    while index < live.size {
        if unsafe { *byte_at(live, index) } != pattern(live, index) {
            fail(79, live);
        }
        unsafe { *byte_at(live, index) = 0xdd };
        index = after(live, index);
    }
    unsafe { heap::deallocate(live.start, live.size, live.align) }
}

fn none() -> Live {
    Live { start: 0 as *mut u8, size: 0, align: 1, tag: 0 }
}

/// Swaps, unless `only_if` is 1 and the slot is taken, or 2 and it is empty.
fn exchange(table: Table, index: usize, new: Live, only_if: u8) -> Option<Live> {
    unsafe {
        let slot = table.0.add(index);
        while operations::swap(&raw mut (*slot).lock, 1) != 0 {}
        let old = (*slot).live;
        let is_empty = old.start.is_null();
        let swaps = only_if == 0 || (only_if == 1) == is_empty;
        if swaps {
            (*slot).live = new;
        }
        operations::atomic_store(&raw mut (*slot).lock, 0);
        if swaps { Some(old) } else { None }
    }
}

/// Random blocks replace each other in slots `first..first + count`.
fn replace(run: Run, state: &mut State, first: usize, count: usize, from: u64, to: u64) {
    let mut done = from;
    while done < to {
        // Filling and draining alternate, so pages become full and empty.
        let fills = if done / 50000 % 2 == 0 { 8 } else { 2 };
        let new = if below(state, 10) < fills {
            let size = any_size(state);
            let align = any_align(state);
            try_make(size, align, done % 2 == 0, state)
        } else {
            none()
        };
        if let Some(old) = exchange(run.table, first + below(state, count as u64), new, 0) {
            release(old);
        }
        done += 1;
    }
}

/// Its destructor allocates and frees.
struct Encore {
    run: Run,
    state: State,
    first: usize,
    count: usize,
}

impl Drop for Encore {
    fn drop(&mut self) {
        replace(self.run, &mut self.state, self.first, self.count, 0, 5);
    }
}

#[thread_local(uses(heap::ENDING))]
static BEFORE: ThreadLocal<Encore>;

#[thread_local(uses(heap::ENDING))]
static AFTER: ThreadLocal<Encore>;

/// A new thread takes over after about `life` steps. It sets one thread local before its heap exists and one
/// after, and both destructors use that heap.
fn churn(run: Run, state: &mut State, first: usize, count: usize, life: u64) {
    let mut done = 0;
    while done < run.rounds {
        let longest = done + life / 2 + next(state) % life;
        let end = if longest < run.rounds { longest } else { run.rounds };
        let before = Encore { run, state: State { random: next(state), allocated: 0 }, first, count };
        let after = Encore { run, state: State { random: next(state), allocated: 0 }, first, count };
        let lives = || {
            let stage = unsafe { thread_local::stage(&raw const BEFORE) };
            let _ = unsafe { thread_local::replace(&raw const BEFORE, Some(before), thread_local::destroy::<Encore>, stage) };
            replace(run, state, first, count, done, end);
            let stage = unsafe { thread_local::stage(&raw const AFTER) };
            let _ = unsafe { thread_local::replace(&raw const AFTER, Some(after), thread_local::destroy::<Encore>, stage) };
        };
        thread::join(lives, || ());
        done = end;
    }
}

/// Even threads allocate and odd ones free, thread 1 with no heap. An unpaired last thread does nothing.
fn pipe(run: Run, state: &mut State, thread: u64, size: usize) {
    if (thread ^ 1) == run.threads {
        return;
    }
    if thread != 1 {
        release(make(1, 1, state));
    }
    let first = (thread / 2) as usize * RING;
    let ring = if size > 100000 { 8 } else { RING };
    let mut done = 0;
    while done < run.rounds {
        let slot = first + done as usize % ring;
        if thread % 2 == 0 {
            let new = if size == 0 {
                let size = any_size(state);
                let align = any_align(state);
                make(size, align, state)
            } else {
                make(size, 8, state)
            };
            while let None = exchange(run.table, slot, new, 1) {}
        } else {
            loop {
                if let Some(old) = exchange(run.table, slot, none(), 2) {
                    release(old);
                    break;
                }
            }
        }
        done += 1;
    }
}

/// Each new thread frees the large block that the last one left.
fn relay(run: Run, state: &mut State, slot: u64) {
    let mut done = 0;
    while done < run.rounds {
        let relays = || {
            if let Some(old) = exchange(run.table, slot as usize, make(262136, 8, state), 0) {
                release(old);
            }
        };
        thread::join(relays, || ());
        done += 1;
    }
}

/// Short-lived heaps leave blocks of one size. A heap uses another size beside them, and a third thread frees them.
fn bystander(run: Run, state: &mut State, thread: u64) {
    let first = thread as usize * 1024;
    let mut done = 0;
    while done < run.rounds {
        let mut other = State { random: next(state), allocated: 0 };
        thread::join(|| fill(run, &mut other, first, 200, 4000), || ());
        state.allocated += other.allocated;
        fill(run, state, first + 200, 800, 128);
        drain(run, first + 200, 800);
        thread::join(|| drain(run, first, 200), || ());
        done += 1;
    }
}

/// Each round has a new size. Other threads free its blocks in two halves, so its pages have left the full queue
/// by the time that they are empty.
fn drift(run: Run, state: &mut State) {
    let mut done = 0;
    while done < run.rounds as usize {
        let size = 256 + 16 * done;
        let mut index = 0;
        while index < SLOTS / 2 {
            fill(run, state, index, 1, size);
            fill(run, state, SLOTS / 2 + index, 1, size);
            index += 1;
        }
        thread::join(|| drain(run, 0, SLOTS / 2), || ());
        fill(run, state, 0, 16, 8000);
        thread::join(|| drain(run, 0, SLOTS), || ());
        done += 1;
    }
}

/// For one thread with little address space. Large blocks use it up, so small and aligned ones fail too.
fn exhaust(run: Run, state: &mut State) {
    let mut done = 0;
    while done < run.rounds {
        exchange(run.table, 0, make(200000, 8, state), 0);
        let large = fill_until_null(run, state, 1, 200000, 8);
        let small = fill_until_null(run, state, large, 8000, 8);
        let aligned = fill_until_null(run, state, small, 100, 64);
        drain(run, 0, aligned);
        done += 1;
    }
}

/// For one thread with little address space. Each size keeps an empty 1 MiB segment, so with 10 MiB left,
/// later sizes and `std`'s 8 MiB block fit only if the heap unmaps those.
fn sweep(run: Run, state: &mut State) {
    let mut taken = 0 as *mut u8;
    let mut count = 0;
    loop {
        let more = unsafe { operations::map_pages(MIB) };
        if more.is_null() {
            break;
        }
        if count == SLOTS {
            fail(70, none());
        }
        unsafe { *(more as *mut *mut u8) = taken };
        taken = more;
        count += 1;
    }
    taken = unmap(taken, 10);

    let mut done = 0;
    while done < run.rounds {
        let mut size = 10000;
        while size < 250000 {
            release(make(size, 8, state));
            size += 1000;
        }
        unsafe { alloc::deallocate_bytes(alloc::allocate_bytes(8 * MIB, 8), 8 * MIB, 8) };
        done += 1;
    }
    unmap(taken, count - 10);
}

/// Each mapping starts with a pointer to the next. This gives the first one left.
fn unmap(mut taken: *mut u8, mut count: usize) -> *mut u8 {
    while count > 0 {
        let next = unsafe { *(taken as *mut *mut u8) };
        unsafe { operations::unmap_pages(taken, MIB) };
        taken = next;
        count -= 1;
    }
    taken
}

/// The first slot left empty.
fn fill_until_null(run: Run, state: &mut State, first: usize, size: usize, align: usize) -> usize {
    let mut index = first;
    loop {
        let new = try_make(size, align, true, state);
        if new.start.is_null() {
            return index;
        }
        if index == SLOTS {
            fail(70, new);
        }
        exchange(run.table, index, new, 0);
        index += 1;
    }
}

/// Each new thread leaves one block, so the heaps have to find the pages that earlier threads started.
fn leave(run: Run, state: &mut State, least: usize, spread: u64) {
    let mut index = 0;
    while index < run.rounds as usize {
        let size = least + below(state, spread);
        thread::join(|| fill(run, state, index, 1, size), || ());
        index += 1;
    }
}

/// In each round eight threads are alive at once, and each leaves one block beside its scratch. Each has to find
/// room in what earlier ones left, while this thread needs a segment of another kind between rounds.
fn overlap(run: Run, state: &mut State, size: usize, step: usize) {
    for round in 0..run.rounds as usize {
        thread::join(|| overlap_from(run, state, 8 * round, size, step), || ());
        fill(run, state, SLOTS / 2, 20, 200000);
        drain(run, SLOTS / 2, 20);
    }
}

fn overlap_from(run: Run, state: &mut State, slot: usize, size: usize, step: usize) {
    let scratch = SLOTS / 2 + slot % 8 * 100;
    for index in 0..100 {
        fill(run, state, scratch + index, 1, size + index * step);
    }
    fill(run, state, slot, 1, size);
    if slot % 8 < 7 {
        thread::join(|| overlap_from(run, state, slot + 1, size, step), || ());
    }
    drain(run, scratch, 100);
}

/// Each new thread makes 60 blocks of a size, and leaves the last. Later ones have to find its page among the other sizes'.
fn leave_last(run: Run, state: &mut State) {
    for slot in 0..run.rounds as usize {
        let size = 8200 + below(state, 50000);
        let leaves = || {
            fill(run, state, SLOTS / 2, 59, size);
            fill(run, state, slot, 1, size);
            drain(run, SLOTS / 2, 59);
        };
        thread::join(leaves, || ());
    }
}

/// A thread leaves one block in each page. A large request finds nothing to free, and the next one has to find
/// the segments gone, since the blocks were freed in between.
fn outlast(run: Run, state: &mut State) {
    let leaves = || {
        fill(run, state, 0, SLOTS, 2048);
        let mut held = 0;
        for index in 0..SLOTS {
            if let Some(live) = exchange(run.table, index, none(), 0) {
                let (page, offset) = (live.start as usize / 65536, live.start as usize % 4096);
                if page != held && offset >= 2048 {
                    held = page;
                    exchange(run.table, index, live, 0);
                } else {
                    release(live);
                }
            }
        }
    };
    thread::join(leaves, || ());
    drop(Vec::<u8>::with_capacity(100 * MIB));
    drain(run, 0, SLOTS);
    drop(vec![1u8; run.rounds as usize * MIB]);
}

/// In each round eight threads are alive at once. Each makes many blocks of one size, and leaves the last, so later
/// threads have to find that page among those of the other sizes.
fn leave_late(run: Run, state: &mut State) {
    for round in 0..run.rounds as usize {
        thread::join(|| leave_late_from(run, state, 8 * round), || ());
    }
}

fn leave_late_from(run: Run, state: &mut State, slot: usize) {
    let (scratch, size) = (SLOTS / 2 + slot % 8 * 1000, 1 + below(state, 1024));
    fill(run, state, scratch, 1000, size);
    fill(run, state, slot, 1, size);
    if slot % 8 < 7 {
        thread::join(|| leave_late_from(run, state, slot + 1), || ());
    }
    drain(run, scratch, 1000);
}

/// Eight threads build and end. Two others then free what they left, a block of each in turn.
fn interleave(run: Run, state: &mut State) {
    for _ in 0..run.rounds {
        thread::join(|| build_from(run, state, 0), || ());
        thread::join(|| free_in_turn(run, 0), || free_in_turn(run, 1));
    }
}

fn build_from(run: Run, state: &mut State, part: usize) {
    fill(run, state, part * (SLOTS / 8), SLOTS / 8, 2000);
    if part < 7 {
        thread::join(|| build_from(run, state, part + 1), || ());
    }
}

fn free_in_turn(run: Run, half: usize) {
    release(make(1, 1, &mut State { random: run.seed, allocated: 0 }));
    for index in 0..SLOTS / 16 {
        for part in 0..8 {
            drain(run, part * (SLOTS / 8) + 2 * index + half, 1);
        }
    }
}

/// One late block of each batch stays. The medium page that the heap kept from the last batch mustn't wait for it.
fn keep_late(run: Run, state: &mut State) {
    for round in 0..run.rounds as usize {
        thread::join(|| fill(run, state, SLOTS - 1, 1, 10240), || ());
        fill(run, state, SLOTS / 2, 280, 10240);
        fill(run, state, round, 1, 10240);
        fill(run, state, SLOTS / 2 + 280, 39, 10240);
        drain(run, SLOTS - 1, 1);
        drain(run, SLOTS / 2, 319);
    }
}

fn nest(depth: u64) {
    if depth > 0 {
        thread::join(|| nest(depth - 1), || ());
    }
}

/// With little address space, the stacks fit only if the heaps unmap the segments that they keep for reuse.
fn respawn(run: Run, state: &mut State) {
    let mut done = 0;
    while done < 4 {
        fill(run, state, 0, SLOTS, 7000);
        drain(run, 0, SLOTS);
        done += 1;
    }
    nest(run.rounds);
}

/// New zeros aren't cleared again, so untouched ones take no memory.
fn hold_zeros(run: Run, state: &mut State) {
    let mut blocks = Vec::new();
    for _ in 0..run.rounds {
        blocks.push(Vec::<u8>::zeroed(140000));
        state.allocated += 140000;
    }
}

fn fill(run: Run, state: &mut State, first: usize, count: usize, size: usize) {
    let mut index = first;
    while index < first + count {
        exchange(run.table, index, make(size, 8, state), 0);
        index += 1;
    }
}

fn drain(run: Run, first: usize, count: usize) {
    let mut index = first;
    while index < first + count {
        if let Some(old) = exchange(run.table, index, none(), 0) {
            release(old);
        }
        index += 1;
    }
}

/// How many bytes it allocated.
fn work(run: Run, thread: u64) -> u64 {
    let mut state = State { random: run.seed.wrapping_mul(1000003).wrapping_add(thread), allocated: 0 };
    let share = SLOTS / run.threads as usize;
    match run.scenario {
        0 => churn(run, &mut state, thread as usize * share, share, 4 * run.rounds),
        1 => churn(run, &mut state, 0, SLOTS, 4 * run.rounds),
        2 => churn(run, &mut state, 0, SLOTS, 20000),
        3 => churn(run, &mut state, 0, 256, 100),
        4 => pipe(run, &mut state, thread, 0),
        5 => pipe(run, &mut state, thread, 8192),
        6 => pipe(run, &mut state, thread, 200000),
        7 => pipe(run, &mut state, thread, 262136),
        8 => relay(run, &mut state, thread),
        9 => bystander(run, &mut state, thread),
        10 => exhaust(run, &mut state),
        11 => sweep(run, &mut state),
        12 => leave(run, &mut state, 16, 1000),
        13 => leave(run, &mut state, 8200, 40000),
        14 => respawn(run, &mut state),
        16 => hold_zeros(run, &mut state),
        17 => overlap(run, &mut state, 32, 80),
        18 => overlap(run, &mut state, 9000, 500),
        19 => leave_last(run, &mut state),
        20 => outlast(run, &mut state),
        21 => leave_late(run, &mut state),
        22 => interleave(run, &mut state),
        23 => keep_late(run, &mut state),
        _ => drift(run, &mut state),
    }
    state.allocated
}

fn work_from(run: Run, thread: u64) -> u64 {
    if thread + 1 == run.threads {
        return work(run, thread);
    }
    let (own, others) = thread::join(|| work(run, thread), || work_from(run, thread + 1));
    own + others
}

fn main() -> u8 {
    let table = Table(unsafe { operations::map_pages(SLOTS * operations::size_of::<Slot>()) } as *mut Slot);
    let scenario = read_number();
    let seed = read_number();
    let threads = read_number();
    let rounds = read_number();
    if threads == 0 || threads > MAX_THREADS {
        return 2;
    }
    let run = Run { scenario, seed, threads, rounds, table };

    // The main thread's heap is never ended, so only `join` allocates here.
    let (allocated, _) = thread::join(|| work_from(run, 0), || ());
    drain(run, 0, SLOTS);

    // A first allocation looks at what was left, which is empty by now.
    let looks = || {
        release(make(1, 1, &mut State { random: seed, allocated: 0 }));
    };
    thread::join(looks, || ());
    print(66, allocated);
    0
}
