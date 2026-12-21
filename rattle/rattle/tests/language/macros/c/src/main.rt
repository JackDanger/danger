// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! This depends on `b` alone, and reaches `a` only through a `$crate`.

use b::Tree::{Leaf, Node};
use b::kitchen::Kitchen;

mod a {
    pub fn unit() -> u8 {
        100
    }
}

fn main() -> u8 {
    let total: u8 = 4;
    let tree = Node {
        left: Box::new(Leaf { total }),
        right: Box::new(Leaf { total: 5 }),
    };

    // The tree weighs 12, so the scale reads ((12 + 1) + (4 + 1) + 3) * 2 + 1.
    b::weigh!(tree, total) + a::unit()
}
