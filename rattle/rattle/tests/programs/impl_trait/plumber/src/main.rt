// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Uses another crate's returned closures, futures and private types.

#![dialect(Rust)]

use pipes::{
    Parts, above, block, checked, compose, counter, curried, down, halves, later, shared, two, xor,
};

fn twice<T: Copy + Send + Sync>(it: T) -> (T, T) {
    (it, it)
}

fn again(n: u8) -> impl Fn(u8) -> u8 {
    compose(curried(n), xor(1))
}

fn closures() {
    let (one, other) = twice(xor(3));
    assert!(one(1) == 2 && other(2) == 1);

    let mut next = counter();
    next();
    assert!(next() == 2);

    assert!(again(1)(2) == 2 && shared(1)() == 1);
    assert!(two().0() == 1 && checked(1)(2));
}

fn first<P: Parts>(it: &P) -> Option<u8> {
    it.parts().next()
}

fn iterators() {
    let (least, mut all) = (1, 0u8);
    for it in above(&[1, 2, 3], &least) {
        all ^= *it;
    }
    for it in halves(4) {
        all ^= it;
    }
    assert!(all == 1);

    assert!(down(2).clone().next() == Some(1));
    assert!(first(&3u8) == 3u8.parts().next());
}

async fn waits() -> u8 {
    later(1).await ^ rewrapped().await ^ 3u8.get().await
}

fn rewrapped() -> impl Future<Output = u8> {
    block(1u8)
}

fn main() {
    closures();
    iterators();
    let _future = waits();
}
