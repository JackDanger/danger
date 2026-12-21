// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn main() {
    for text in ["", "a", "é", "ab€", "𝄞x𝄞"] {
        let mut rest = text.char_indices();
        rest.next();
        println!("{:?} {:?} {:?}", text.chars().last(), text.char_indices().last(), rest.last());
    }
}
