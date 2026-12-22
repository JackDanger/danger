// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The indices of a loop, which threads claim one at a time.

ghost { from RattleLemmas.Options use IfSome };

use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering::Relaxed;

#[derive(Drop)]
pub struct Indices {
    next: AtomicUsize,
    count: usize,
}

impl Indices {
    pub fn new(count: usize) -> Self
        ensures { result.count ≡ count }
    {
        Indices {
            next: AtomicUsize::new(0),
            count,
        }
    }

    pub fn claim(&self) -> Option<usize>
        ensures { IfSome result (λ index. index < self.now.count) }
    {
        let index = self.next.fetch_add(1, Relaxed);
        if index < self.count {
            Some(index)
        } else {
            None
        }
    }
}
