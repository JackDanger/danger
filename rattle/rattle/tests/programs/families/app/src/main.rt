// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use store::{Depth, Store, replace};

struct OnHeap<T> {
    value: Box<T>,
}

impl<T: Depth> Depth for OnHeap<T> {
    fn depth(&self) -> u8 {
        T::depth(&self.value) | 1
    }
}

struct Heap;

impl Store for Heap {
    type Of<T: Depth> = OnHeap<T>;

    fn put<T: Depth>(value: T) -> OnHeap<T> {
        OnHeap {
            value: Box::new(value),
        }
    }

    fn peek<T: Depth>(stored: &OnHeap<T>) -> &T {
        &stored.value
    }

    fn map<A: Depth, B: Depth, F: Fn(A) -> B>(stored: OnHeap<A>, f: F) -> OnHeap<B> {
        Heap::put(f(*stored.value))
    }

    fn newer<T>(old: T, new: T) -> T {
        new
    }
}

/// Its type's witnesses are its argument's own.
struct Inline;

impl Store for Inline {
    type Of<T: Depth> = T;

    fn put<T: Depth>(value: T) -> T {
        value
    }

    fn peek<T: Depth>(stored: &T) -> &T {
        stored
    }

    fn map<A: Depth, B: Depth, F: Fn(A) -> B>(stored: A, f: F) -> B {
        f(stored)
    }

    fn newer<T>(earlier: T, later: T) -> T {
        drop(earlier);
        later
    }
}

fn main() -> u8 {
    replace::<Heap>(replace::<Inline>(1, 2), 7)
}
