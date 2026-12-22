// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::ptr::null_mut;
use std::sync::atomic::AtomicPtr;
use std::sync::atomic::Ordering::{AcqRel, Acquire, Relaxed, SeqCst};

struct Node {
    value: u64,
    next: *mut Node,
}

fn push(top: &AtomicPtr<Node>, value: u64) {
    let node = Box::into_raw(Box::new(Node { value, next: top.load(Relaxed) }));
    while let Err(found) = top.compare_exchange_weak(unsafe { (*node).next }, node, AcqRel, Acquire) {
        unsafe { (*node).next = found };
    }
}

fn null_like<'a>(_number: &'a u8) -> AtomicPtr<&'a u8> {
    AtomicPtr::default()
}

fn outlives_what_its_type_borrows() {
    let _pointer;
    let number = 1;
    _pointer = null_like(&number);
}

fn main() {
    outlives_what_its_type_borrows();

    let mut top: AtomicPtr<Node> = AtomicPtr::default();
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| (1..=100).for_each(|value| push(&top, value)));
        }
    });
    println!("{}", top.compare_exchange(null_mut(), null_mut(), SeqCst, SeqCst).is_err());

    let (mut next, mut total) = (top.swap(null_mut(), SeqCst), 0);
    while !next.is_null() {
        let node = unsafe { Box::from_raw(next) };
        total += node.value;
        next = node.next;
    }
    println!("{total} {}", top.get_mut().is_null());
}
