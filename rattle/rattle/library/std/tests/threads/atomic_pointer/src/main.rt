// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Safe code that uses an `AtomicPtr` needs no proof. To follow the pointer, see `core`'s test `handoff`.

#![dialect(Rust)]

use std::ptr::{self, null_mut};
use std::sync::atomic::AtomicPtr;
use std::sync::atomic::Ordering::{AcqRel, Acquire, Release, SeqCst};
use std::thread;

static LATEST: AtomicPtr<u32> = AtomicPtr::new(null_mut());

struct Node<T> {
    value: T,
    next: AtomicPtr<Node<T>>,
}

fn node<T>(value: T) -> Node<T> {
    Node { value, next: AtomicPtr::default() }
}

fn raw<T>(value: T) -> *mut T {
    Box::into_raw(Box::new(value))
}

fn append<T>(last: &Node<T>, value: T) -> bool {
    last.next.compare_exchange(null_mut(), raw(node(value)), AcqRel, Acquire).is_ok()
}

fn main() {
    let (mut head, mut one, mut other) = (node(0u8), false, false);
    thread::scope(|scope| {
        scope.spawn(|| one = append(&head, 1));
        scope.spawn(|| other = append(&head, 2));
    });
    assert!(one != other && head.value == 0);
    *head.next.get_mut() = null_mut();
    assert!(head.next.into_inner().is_null());

    let (first, second) = (raw(1), raw(2));
    LATEST.store(first, Release);
    assert!(ptr::eq(LATEST.swap(second, SeqCst), first));
    assert!(LATEST.fetch_update(SeqCst, SeqCst, |_| Some(first)).is_ok());
    assert!(ptr::eq(LATEST.load(Acquire), first));
}
