// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! `nth` and `nth_back` of an owning iterator, and the order in which they drop what they pass.

struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        print!(" -{}", self.0);
    }
}

fn main() {
    for (front, back) in [
        (0, 0),
        (2, 1),
        (1, 3),
        (5, 0),
        (6, 0),
        (0, 9),
        (usize::MAX, usize::MAX),
    ] {
        let mut items = (0..6).map(Loud).collect::<Vec<_>>().into_iter();
        print!("{front} {back}:");
        print!(" {:?}", items.nth(front).map(|it| it.0));
        print!(" {:?}", items.nth_back(back).map(|it| it.0));
        print!(" {} left", items.len());
        drop(items);
        println!();
    }
    let stepped: Vec<u32> = (0..20)
        .collect::<Vec<_>>()
        .into_iter()
        .skip(3)
        .step_by(5)
        .collect();
    println!("{stepped:?}");
}
