// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each of these is a mistake.

fn not_iterable() {
    for _ in ..3 {}
}

fn no_end() {
    (0u8..).rev();
}

fn too_long_to_count() -> usize {
    (0..3u64).len()
}

fn not_references() {
    (0..3u8).copied();
}

fn refutable() {
    for 1 in 0..3 {}
}

fn assigns_the_variable() {
    for index in 0..3u8 {
        index = 1;
    }
}

fn iterates_twice() {
    let range = 0..3u8;
    for _ in range {}
    for _ in range {}
}

fn changes_the_items(items: &mut [u8; 2]) {
    for item in items.iter() {
        items[0] = *item;
    }
}

fn item_outlives_the_array() -> Option<&'static u8> {
    let items = [1];
    items.iter().filter(|item| **item > 0).map(|item| item).rev().next()
}
