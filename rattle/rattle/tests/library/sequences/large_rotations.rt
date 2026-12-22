// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! Rotating takes little stack, whatever the size of an element.

const SIZE: usize = 1 << 20;

fn main() {
    let mut bytes = vec![0u8; 4 * SIZE];
    let (items, _) = bytes.as_chunks_mut::<SIZE>();
    for (index, item) in items.iter_mut().enumerate() {
        item[5] = index as u8;
    }
    for count in 0..=4 {
        items.rotate_left(count);
        print!("{} ", items[0][5]);
        items.rotate_right(count);
        println!("{}", items[0][5]);
    }
}
