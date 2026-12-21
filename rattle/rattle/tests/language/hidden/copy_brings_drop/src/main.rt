// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Under `T: Copy`, a type holds the same `Drop` as at the caller. The status is 0 if so.

use core::any::{Any, TypeId};

trait Source {
    type Item;
}

#[derive(Drop)]
struct Once<T>(T);

impl<T: Drop> Source for Once<T> {
    type Item = T;
}

#[derive(Drop)]
struct Started<S: Source>(S);

fn start<T: Copy>(value: T) -> Started<Once<T>> {
    Started(Once(value))
}

fn main() -> u8 {
    let (pair, array) = (start((1u8, 2u8)), start([1u8; 2]));
    (pair.type_id() != TypeId::of::<Started<Once<(u8, u8)>>>()
        || array.type_id() != TypeId::of::<Started<Once<[u8; 2]>>>()) as u8
}
