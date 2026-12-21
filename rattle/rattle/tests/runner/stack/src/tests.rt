// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use super::*;

#[test]
fn starts_empty() {
    let stack: Stack<u8> = Stack::new();
    check(stack.is_empty());
}

#[test]
fn reads_private_fields() {
    let stack = Stack::of(3u8).push(4);
    match &stack.top {
        Some(node) => check(node.value == 4),
        None => abort(),
    }
}

mod nested {
    use crate::{Stack, Weigh, check};

    #[test]
    fn calls_both_impls_through_dyn() {
        let (stack, number) = (Stack::of(true), 5u8);
        let (of_test, of_library): (&dyn Weigh, &dyn Weigh) = (&stack, &number);
        check(of_test.weigh() == 1 && of_library.weigh() == 10);
    }
}
