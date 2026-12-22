// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An array's `rest @ ..` doesn't panic, and binds the elements that are left.
#![total]

pub fn copied(items: [u8; 3]) -> [u8; 2]
    ensures { result ≡ drop 1 items }
{
    let [_first, rest @ ..] = items;
    rest
}

pub fn shared<T>(items: &[T; 3]) -> &[T; 2]
    ensures { result.now ≡ drop 1 items.now }
{
    let [_first, rest @ ..] = items;
    rest
}

pub fn middle(items: &[u8; 4]) -> &[u8; 2] {
    let [_, middle @ .., _] = items;
    middle
}

pub fn overwritten(items: &mut [u8; 3])
    ensures { items.new ≡ [ 1, 2, 3 ] }
{
    let [first, rest @ ..] = items;
    *first = 1;
    *rest = [2, 3];
}
