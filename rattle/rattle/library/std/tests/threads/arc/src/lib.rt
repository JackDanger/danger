// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a proof can do with an `Arc`.

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

pub fn changes_a_copy(first: u8) -> (u8, u8)
    ensures { result.0 ≡ 2 }
    ensures { result.1 ≡ first }
{
    let mut changed = Arc::new(first);
    let kept = changed.clone();
    *Arc::make_mut(&mut changed) = 2;
    (*changed, *kept)
}

pub fn sends_one(count: Arc<AtomicUsize>) {
    let other = count.clone();
    thread::join(move || other.fetch_add(1, Ordering::Relaxed), move || Arc::into_inner(count));
}

pub fn shares_one<T: Send + Sync>(shared: &Arc<T>) -> (Arc<T>, Arc<T>) {
    thread::join(move || shared.clone(), move || shared.clone())
}

pub fn are_equal(left: &Arc<u8>, right: &Arc<u8>) -> bool
    ensures { result ≡ true → left.now ≡ right.now }
{
    Arc::ptr_eq(left, right) || **left == **right
}

pub fn is_same_text(left: &Arc<str>, right: &Arc<str>) -> bool
    ensures { result ≡ true → left.now ≡ right.now }
{
    Arc::ptr_eq(left, right)
}
