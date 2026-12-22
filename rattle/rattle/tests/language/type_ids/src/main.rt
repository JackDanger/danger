// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Ids agree across crates, and differ between like-named types and between named impls.

use core::any::{Any, TypeId};

trait Key {
    fn key(&self) -> u8;
}

#[derive(Clone, Copy)]
struct Point(u8, u8);

impl Key for Point as ByX {
    fn key(&self) -> u8 {
        self.0
    }
}

impl Key for Point as ByY {
    fn key(&self) -> u8 {
        self.1
    }
}

#[derive(Clone, Copy)]
#[keyed_by(Key)]
struct Keyed<T: Key>(T);

fn differ<A: Any, B: Any>() -> bool {
    TypeId::of::<A>() != TypeId::of::<B>()
}

fn main() -> u8 {
    let shared = TypeId::of::<Option<usize>>();
    let checks = [
        left::shared_id() == shared && right::shared_id() == shared,
        left::id_of_option::<usize>() == shared && right::id_of_option::<u64>() != shared,
        differ::<left::Twin, right::Twin>(),
        left::read_twin(&left::Twin(7)) == Some(7),
        left::read_twin(&right::Twin(7)).is_none(),
        differ::<Keyed<ByX>, Keyed<ByY>>() && !differ::<Keyed<ByX>, Keyed<ByX>>(),
    ];
    for index in 0..checks.len() {
        if !checks[index] {
            return index as u8 + 1;
        }
    }
    0
}
