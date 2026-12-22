// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each check gives its own status.

use std::cell::{OnceCell, RefCell};
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering::{Relaxed, SeqCst};
use std::sync::{Arc, Mutex};
use std::thread::{self, Builder};
use std::thread_local::{self, ThreadLocal};

struct Noisy<'a>(&'a AtomicUsize, u32);

impl Drop for Noisy<'_> {
    fn drop(&mut self) {
        self.0.fetch_add(1, Relaxed);
    }
}

impl<'a> Clone for Noisy<'a> {
    fn clone(&self) -> Noisy<'a> {
        Noisy(self.0, self.1)
    }
}

fn atomics() -> bool {
    let word = AtomicUsize::new(!0);
    let wrapped = word.fetch_add(2, Relaxed) == !0 && word.load(SeqCst) == 1;
    let swapped = match (word.compare_exchange(1, 5, SeqCst, Relaxed), word.compare_exchange(1, 6, Relaxed, Relaxed)) {
        (Ok(1), Err(5)) => true,
        _ => false,
    };
    let updated = match word.fetch_update(Relaxed, Relaxed, |n| if n == 5 { Some(1 << 40) } else { None }) {
        Ok(5) => word.load(Relaxed) == 1 << 40,
        _ => false,
    };
    let refused = match word.fetch_update(Relaxed, Relaxed, |_| None) {
        Err(n) => n == 1 << 40,
        Ok(_) => false,
    };
    wrapped && swapped && updated && refused
}

fn arcs() -> bool {
    let drops = AtomicUsize::new(0);
    let mut first = Arc::new(Noisy(&drops, 1));
    let second = first.clone();
    let is_shared = Arc::ptr_eq(&first, &second);

    Arc::make_mut(&mut first).1 = 2;
    let is_apart = !Arc::ptr_eq(&first, &second) && first.1 == 2 && second.1 == 1;

    Arc::make_mut(&mut first).1 = 3;
    let third = first.clone();
    let in_place = third.1 == 3 && drops.load(Relaxed) == 0;

    drop(second);
    drop(first);
    let one_left = Arc::into_inner(third.clone()).is_none() && drops.load(Relaxed) == 1;

    let last = Arc::into_inner(third);
    let is_taken = last.is_some() && drops.load(Relaxed) == 1;
    drop(last);
    is_shared && is_apart && in_place && one_left && is_taken && drops.load(Relaxed) == 2
}

fn is_ok<T: Drop, E: Drop>(result: Result<T, E>) -> bool {
    match result {
        Ok(_) => true,
        Err(_) => false,
    }
}

fn cells() -> bool {
    let cell = RefCell::new(1u32);
    let shared = match (cell.try_borrow(), cell.try_borrow()) {
        (Ok(a), Ok(b)) => *a + *b == 2 && !is_ok(cell.try_borrow_mut()),
        _ => false,
    };
    let written = match cell.try_borrow_mut() {
        Ok(mut it) => {
            *it += 1;
            *it == 2 && !is_ok(cell.try_borrow()) && !is_ok(cell.try_borrow_mut())
        }
        Err(_) => false,
    };
    shared && written && is_ok(cell.try_borrow()) && cell.into_inner() == 2
}

fn once() -> bool {
    let drops = AtomicUsize::new(0);
    let cell = OnceCell::new();
    assert!(cell.get().is_none());
    let first = cell.get_or_init(|| Noisy(&drops, 1));
    let second = cell.get_or_init(|| Noisy(&drops, 2));
    assert!(matches!(cell.get(), Some(Noisy(_, 1))));
    let is_first = first.1 == 1 && second.1 == 1 && drops.load(Relaxed) == 0;
    drop(cell);
    drop(OnceCell::<Noisy>::new());
    is_first && drops.load(Relaxed) == 1
}

fn count(total: &AtomicUsize, shared: Arc<u32>) {
    let mut round = 0;
    while round < 1000 {
        let copy = shared.clone();
        total.fetch_add(*copy as usize, Relaxed);
        round += 1;
    }
}

fn scopes() -> bool {
    let total = &AtomicUsize::new(0);
    let drops = &AtomicUsize::new(0);
    let shared = &Arc::new(1u32);
    let locked = &Mutex::new(0u32);

    let answer = thread::scope(|scope| {
        let mut started = 0;
        while started < 8 {
            let spawned = Builder::new().stack_size(1 << 20).spawn_scoped(scope, move || {
                thread::scope(|inner| {
                    inner.spawn(move || count(total, shared.clone()));
                    count(total, shared.clone());
                });
                *locked.lock() += 1;
                Noisy(drops, 0)
            });
            if !is_ok(spawned) {
                return 0;
            }
            started += 1;
        }
        started
    });
    answer == 8 && total.load(Relaxed) == 16000 && drops.load(Relaxed) == 8 && *locked.lock() == 8
}

fn builders() -> bool {
    let shared = Arc::new(7u32);
    let theirs = shared.clone();
    match Builder::new().stack_size(1 << 20).spawn(move || *theirs + 1) {
        Ok(handle) => handle.join() == 8 && thread::scope(|_| *shared) == 7,
        Err(_) => false,
    }
}

#[thread_local]
static KEPT: ThreadLocal<Noisy<'static>>;

fn keep(drops: &'static AtomicUsize) {
    let value = Some(Noisy(drops, 0));
    let destructor = thread_local::destroy::<Noisy<'static>>;
    unsafe { thread_local::replace(&raw const KEPT, value, destructor, thread_local::stage(&raw const KEPT)) };
}

/// Each kind of thread that can be waited for drops its own first.
fn thread_locals() -> bool {
    let drops: &'static AtomicUsize = Box::leak(Box::new(AtomicUsize::new(0)));

    thread::scope(|scope| {
        scope.spawn(move || keep(drops));
        is_ok(Builder::new().spawn_scoped(scope, move || keep(drops)))
    });
    thread::join(move || keep(drops), || {});
    thread::spawn(move || keep(drops)).join();
    match Builder::new().spawn(move || keep(drops)) {
        Ok(handle) => handle.join(),
        Err(_) => {}
    }
    drops.load(Relaxed) == 5
}

fn main() -> u8 {
    if !atomics() {
        1
    } else if !arcs() {
        2
    } else if !cells() {
        3
    } else if !scopes() {
        4
    } else if !builders() {
        5
    } else if !once() {
        6
    } else if !thread_locals() {
        7
    } else {
        0
    }
}
