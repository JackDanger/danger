// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn main() {
    let text = "aé€𝄞".repeat(12);
    let all: Vec<(usize, char)> = text.char_indices().collect();
    let mut wrong = 0;
    for first in 0..=all.len() {
        for index in [0, 1, 2, 31, 32, 33, 47, 48, usize::MAX] {
            let mut rest = text.char_indices();
            for _ in 0..first {
                rest.next();
            }
            let found = rest.nth(index);
            wrong += (found != all[first..].get(index).copied()) as u32;
            wrong += (rest.offset() + rest.as_str().len() != text.len()) as u32;
        }
    }
    println!("{wrong} {:?}", text.char_indices().skip(5).step_by(20).collect::<Vec<_>>());
}
