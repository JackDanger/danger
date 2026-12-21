// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The result's lifetime is bound by `make`, and mustn't be taken for one that the field binds.

struct Mapper<T> {
    map: fn(T) -> T,
}

impl<T> Copy for Mapper<T> {}

impl<T> Clone for Mapper<T> {
    fn clone(&self) -> Self {
        loop {}
    }
}

fn accepted<'a>(make: fn(&u8) -> Mapper<&u8>, byte: &'a u8) -> &'a u8 {
    let map = make(byte).map;
    map(byte)
}

fn refused(make: fn(&u8) -> Mapper<&u8>, byte: &u8, long: &'static u8) -> &'static u8 {
    let map = make(byte).map;
    map(long)
}
