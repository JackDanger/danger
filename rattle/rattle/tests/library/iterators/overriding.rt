// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

/// Each method gives its own number, to show which one ran.
struct Marked;

impl Iterator for Marked {
    type Item = u8;

    fn next(&mut self) -> Option<u8> {
        None
    }

    fn nth(&mut self, _index: usize) -> Option<u8> {
        Some(1)
    }

    fn count(self) -> usize {
        2
    }

    fn last(self) -> Option<u8> {
        Some(3)
    }
}

impl DoubleEndedIterator for Marked {
    fn next_back(&mut self) -> Option<u8> {
        None
    }

    fn nth_back(&mut self, _index: usize) -> Option<u8> {
        Some(4)
    }
}

fn count_of<I: Iterator>(items: I) -> usize {
    items.count()
}

fn main() {
    println!("{:?} {} {:?}", Marked.skip(9).next(), count_of(Marked), Marked.last());
    println!("{:?} {:?}", Marked.rev().nth(9), Box::new(Marked).nth(9));
}
