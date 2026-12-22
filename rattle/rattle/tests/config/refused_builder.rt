// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Linux refuses these stacks, and the program goes on. Each check gives its own status.

use core::operations::addr;
use std::array;
use std::io::ErrorKind;
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering::Relaxed;
use std::thread::{self, Builder};

const ROUNDS: usize = 200_000;

/// Leaking even 4 bytes in each round would fill more than this.
const SEGMENT: usize = 512 << 10;

struct Noisy<'a>(&'a AtomicUsize);

impl Drop for Noisy<'_> {
    fn drop(&mut self) {
        self.0.fetch_add(1, Relaxed);
    }
}

fn huge() -> Builder {
    Builder::new().stack_size(0xffff_ffff_ffff_ffff)
}

fn result(_held: Noisy<'_>) -> [usize; 8] {
    [0; 8]
}

fn is_refused(drops: &'static AtomicUsize) -> bool {
    let held = Noisy(drops);
    match huge().spawn(move || result(held)) {
        Ok(handle) => {
            handle.join();
            false
        }
        Err(error) => error.kind() == ErrorKind::WouldBlock,
    }
}

/// The scope has to end, though one of its threads never started.
fn is_refused_in_scope(drops: &AtomicUsize) -> bool {
    let held = Noisy(drops);
    thread::scope(move |scope| match huge().spawn_scoped(scope, move || result(held)) {
        Ok(_) => false,
        Err(error) => error.kind() == ErrorKind::WouldBlock,
    })
}

/// Where the heap puts a block of each size up to 256 bytes, which covers all that a spawn allocates.
fn segments() -> [usize; 64] {
    array::from_fn(|index| unsafe { addr(vec![0u32; index + 1].leak().as_ptr()) / SEGMENT })
}

fn still_spawns(drops: &'static AtomicUsize) -> bool {
    let in_scope = thread::scope(|scope| {
        let refused = huge().spawn_scoped(scope, || {}).is_err();
        refused && Builder::new().spawn_scoped(scope, move || Noisy(drops)).is_ok()
    });
    match Builder::new().spawn(|| 7) {
        Ok(handle) => handle.join() == 7 && in_scope,
        Err(_) => false,
    }
}

fn main() -> u8 {
    let drops: &'static AtomicUsize = Box::leak(Box::new(AtomicUsize::new(0)));
    let before = segments();

    let mut round = 0;
    while round < ROUNDS {
        if !is_refused(drops) {
            return 1;
        }
        if !is_refused_in_scope(drops) {
            return 2;
        }
        round += 1;
    }

    if drops.load(Relaxed) != 2 * ROUNDS {
        3
    } else if segments() != before {
        4
    } else if !still_spawns(drops) || drops.load(Relaxed) != 2 * ROUNDS + 1 {
        5
    } else {
        0
    }
}
