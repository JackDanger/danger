// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn half(number: u32) -> u32 {
    assert_eq!(number % 2, 0, "{number} is odd");
    number / 2
}

fn main() {
    let show = |number| println!("{}", half(number));
    show(4);
    show(5);
    unreachable!()
}
