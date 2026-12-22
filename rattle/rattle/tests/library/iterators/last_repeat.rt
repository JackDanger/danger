// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::iter::repeat_n;

struct Loud {
    is_clone: bool,
}

impl Clone for Loud {
    fn clone(&self) -> Loud {
        print!("clone ");
        Loud { is_clone: true }
    }
}

impl Drop for Loud {
    fn drop(&mut self) {
        print!("drop ");
    }
}

fn show(item: Option<Loud>) {
    let is_clone = item.map(|item| item.is_clone);
    println!("{is_clone:?}");
}

fn main() {
    for count in [0, 1, 2, 5] {
        show(repeat_n(Loud { is_clone: false }, count).last());
    }
    show(repeat_n(Loud { is_clone: false }, 3).fuse().last());

    // Both ends have been taken.
    for count in [2, 5] {
        let mut items = repeat_n(Loud { is_clone: false }, count);
        show(items.next());
        show(items.next_back());
        show(items.last());
    }
}
