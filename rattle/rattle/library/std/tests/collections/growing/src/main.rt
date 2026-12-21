// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Vectors that grow into mappings keep their elements, and the pointers among them stay valid.

/// 64 MiB of them.
const WORDS: u64 = 8388608;

const BOXES: u64 = 100000;

fn main() -> u8 {
    let mut words = Vec::new();
    let mut boxes = Vec::new();
    let mut count: u64 = 0;
    while count < WORDS {
        words.push(count);
        if count < BOXES {
            boxes.push(Box::new(count));
        }
        count = count.wrapping_add(1);
    }

    while let Some(word) = words.pop() {
        count = count.wrapping_sub(1);
        if word != count {
            return 1;
        }
        if count < BOXES {
            let Some(boxed) = boxes.pop() else { return 2 };
            if *boxed != count {
                return 3;
            }
        }
    }
    if count == 0 { 0 } else { 4 }
}
