// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! In 256 MiB of address space, the stacks that ended threads leave are unmapped before a request fails.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread::{self, Builder, JoinHandle};
use std::time::Duration;

const KIB: usize = 1024;
const MIB: usize = 1024 * KIB;
const SMALL_STACK: usize = 256 * KIB;
const FILLERS: usize = 160;

const FILLING: usize = 1;
const ENDING: usize = 2;
const ASKING: usize = 3;
const DONE: usize = 4;

static STAGE: AtomicUsize = AtomicUsize::new(0);
static FILLED: AtomicUsize = AtomicUsize::new(0);

fn pause() {
    thread::sleep(Duration::from_millis(2));
}

fn wait_for(stage: usize) {
    while STAGE.load(Ordering::SeqCst) < stage {
        pause();
    }
}

fn first_allocation() -> bool {
    let mut bytes = Vec::<u8>::new();
    bytes.try_reserve(1).is_ok()
}

/// Each has the default stack of 32 MiB, and allocates nothing.
fn two_threads(until: usize) -> (JoinHandle<()>, JoinHandle<()>) {
    (thread::spawn(move || wait_for(until)), thread::spawn(move || wait_for(until)))
}

/// A thread leaves its stack just after it is joined.
fn join(handle: JoinHandle<()>) {
    handle.join();
    thread::sleep(Duration::from_millis(50));
}

fn end(threads: (JoinHandle<()>, JoinHandle<()>)) {
    join(threads.0);
    join(threads.1);
}

/// Blocks take most of what is free, then stacks, and then the pages of the fillers' heaps.
fn fill(blocks: &mut Vec<Vec<u8>>, waiting: &mut Vec<JoinHandle<()>>) {
    for size in [16 * MIB, MIB] {
        loop {
            let mut block = Vec::new();
            if block.try_reserve_exact(size).is_err() {
                break;
            }
            blocks.push(block);
        }
    }
    while let Ok(handle) = Builder::new().stack_size(SMALL_STACK).spawn(|| wait_for(DONE)) {
        waiting.push(handle);
    }
    STAGE.store(FILLING, Ordering::SeqCst);
    while FILLED.load(Ordering::SeqCst) < FILLERS {
        pause();
    }
}

fn main() -> u8 {
    end(two_threads(0));
    drop(Vec::<u8>::with_capacity(200 * MIB));

    end(two_threads(0));
    join(thread::spawn_with_stack(200 * MIB, || ()));

    let mut blocks = Vec::with_capacity(256);
    let mut waiting = Vec::with_capacity(2 * FILLERS);
    let ending = two_threads(ENDING);
    let asking = thread::spawn_with_stack(SMALL_STACK, || {
        wait_for(ASKING);
        first_allocation()
    });
    for _ in 0..FILLERS {
        waiting.push(thread::spawn_with_stack(SMALL_STACK, || {
            wait_for(FILLING);
            first_allocation();
            FILLED.fetch_add(1, Ordering::SeqCst);
            wait_for(DONE);
        }));
    }
    fill(&mut blocks, &mut waiting);

    STAGE.store(ENDING, Ordering::SeqCst);
    end(ending);
    STAGE.store(ASKING, Ordering::SeqCst);
    let has_memory = asking.join();

    STAGE.store(DONE, Ordering::SeqCst);
    for handle in waiting {
        handle.join();
    }
    if has_memory { 0 } else { 1 }
}
