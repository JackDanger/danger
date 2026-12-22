// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

#[derive(Clone)]
struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("dropping {}", self.0);
    }
}

fn shorten<'a>(items: std::array::IntoIter<&'static str, 2>) -> std::array::IntoIter<&'a str, 2> {
    items
}

fn main() {
    let mut items = [Loud(1), Loud(2), Loud(3), Loud(4)].into_iter();
    items.next();
    items.next_back();

    let copy = items.clone();
    items.as_mut_slice()[0].0 = 7;
    println!("{} {}", items.len(), copy.as_slice()[0].0);

    for word in shorten(["a", "b"].into_iter()).rev() {
        println!("{word}");
    }
    println!("{:?} {}", [0u8; 0].into_iter().next(), [(); 3].into_iter().count());

    // With an Option for each item, this overflowed the stack.
    let mut sum = 0;
    for item in [1u64; 49152] {
        sum += item;
    }
    println!("{sum}");
}
