// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use super::*;
use std::{slice, thread};

#[global_allocator]
static ALLOCATOR: Allocator = Allocator;

#[test]
fn each_size_gets_the_smallest_class_that_fits() {
    for size in 1..=LARGEST {
        let class = class_of_size(size);
        assert!(size <= size_of_class(class) && size_of_class(class) % 16 == 0);
        assert!(class == 0 || size_of_class(class - 1) < size);
        assert!(!size.is_power_of_two() || size_of_class(class) == size.max(16));
    }
}

/// A block whose bytes are all `mark`.
struct Marked {
    start: *mut u8,
    layout: Layout,
    mark: u8,
}

unsafe impl Send for Marked {}

impl Marked {
    fn check(&self, length: usize) {
        assert_eq!(self.start.addr() % self.layout.align(), 0);
        assert!(unsafe { slice::from_raw_parts(self.start, length) }.iter().all(|&byte| byte == self.mark));
    }

    fn fill(&mut self, mark: u8) {
        unsafe { self.start.write_bytes(mark, self.layout.size()) };
        self.mark = mark;
    }
}

/// Makes, resizes and frees random blocks in slots that other threads use too.
fn churn(slots: &[Mutex<Option<Marked>>], mut state: u64) {
    let mut random = |below: usize| {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        (state >> 33) as usize % below
    };

    for _ in 0..20_000 {
        let limit = if random(500) == 0 { 2 * LARGEST } else { 1 << random(12) };
        let size = 1 + random(limit);
        let mut slot = lock(&slots[random(slots.len())]);

        let mut block = match slot.take() {
            None => {
                let layout = Layout::from_size_align(size, if random(20) == 0 { 1 << random(14) } else { 8 }).unwrap();
                Marked { start: unsafe { Allocator.alloc_zeroed(layout) }, layout, mark: 0 }
            }
            Some(block) => block,
        };
        block.check(block.layout.size());

        if random(3) == 0 {
            unsafe { Allocator.dealloc(block.start, block.layout) };
            continue;
        }

        let kept = size.min(block.layout.size());
        block.start = unsafe { Allocator.realloc(block.start, block.layout, size) };
        block.layout = Layout::from_size_align(size, block.layout.align()).unwrap();
        block.check(kept);
        block.fill(random(256) as u8);
        *slot = Some(block);
    }
}

#[test]
fn blocks_keep_their_bytes_as_threads_come_and_go() {
    let slots: Vec<_> = (0..20_000).map(|_| Mutex::new(None)).collect();
    for round in 0..4 {
        thread::scope(|scope| {
            for thread in 0..8 {
                let slots = &slots;
                scope.spawn(move || churn(slots, 8 * round + thread));
            }
        });
    }
}

#[test]
fn a_span_is_whole_after_its_pages_went_back() {
    for size in [1000, 3000] {
        let blocks: Vec<_> = (0..2 * CHUNK / size).map(|at| vec![at as u8; size]).collect();
        assert!(blocks.iter().enumerate().all(|(at, block)| block[0] == at as u8 && block[size - 1] == at as u8));
    }
}
