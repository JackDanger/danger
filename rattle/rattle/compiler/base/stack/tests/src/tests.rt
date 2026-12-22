// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::count;
use stack::Stack;

#[test]
fn goes_a_million_calls_deep() {
    let mut has_seen_zero = false;
    assert_eq!(count(1_000_000, &mut has_seen_zero), 1_000_000);
    assert!(has_seen_zero);
}

#[test]
fn drops_what_is_left() {
    let mut stack = Stack::new();
    for length in 0..9usize {
        stack.push(vec![0u8; length]);
    }
    for length in (3..9usize).rev() {
        assert_eq!(stack.pop().map(|it| it.len()), Some(length));
    }
    assert!(!stack.is_empty());
}
