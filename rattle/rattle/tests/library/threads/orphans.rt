// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A scoped thread's result is dropped once before the scope ends, whether its handle or its thread goes first.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

struct Counted<'a>(&'a AtomicUsize);

impl Drop for Counted<'_> {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

#[partial]
fn main() {
    let (drops, may_finish) = (AtomicUsize::new(0), AtomicUsize::new(0));
    thread::scope(|scope| {
        let early = scope.spawn(|| {
            while may_finish.load(Ordering::SeqCst) == 0 {}
            Counted(&drops)
        });
        assert!(!early.is_finished());
        drop(early);

        let late = scope.spawn(|| Counted(&drops));
        while !late.is_finished() {}
        assert!(drops.load(Ordering::SeqCst) == 0);
        drop(late);
        drop(scope.spawn(|| Counted(&drops)).join());
        assert!(drops.load(Ordering::SeqCst) == 2);

        may_finish.store(1, Ordering::SeqCst);
        for _ in 0..500 {
            scope.spawn(|| Counted(&drops));
        }
    });
    assert!(drops.load(Ordering::SeqCst) == 503);
}
