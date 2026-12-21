// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Swapping takes little stack, whatever the size.

const SIZE: usize = 1 << 20;

#[unconfined]
fn main() {
    let mut first = vec![1u8; SIZE];
    let mut second = vec![2u8; SIZE];
    if let (Some(one), Some(other)) = (first.as_mut_array::<SIZE>(), second.as_mut_array::<SIZE>()) {
        std::mem::swap(one, other);
    }
    println!("{:?} {:?} {:?} {:?}", first.first(), first.last(), second.first(), second.last());
}
