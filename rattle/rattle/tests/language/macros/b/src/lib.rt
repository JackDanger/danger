// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each name here that `a`'s macros use too has to keep its own meaning.

#[derive(Drop, a::Weigh)]
pub enum Tree<T> {
    Leaf { total: T },
    Node { left: Box<Tree<T>>, right: Box<Tree<T>> },
}

pub mod kitchen {
    use a::scale;

    scale!($ Kitchen, weigh, |total| total + unit());

    fn unit() -> u8 {
        3
    }
}
