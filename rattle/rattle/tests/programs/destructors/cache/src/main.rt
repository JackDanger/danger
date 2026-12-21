// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each thread caches the last square that it computed, and keeps a spare box for the next one.

#![total]

use access::thread_local;
use std::alloc::Global;
use std::thread;

#[derive(Drop)]
struct Spare(Box<u8>);

#[derive(Drop)]
struct Entry {
    key: u8,
    square: Box<u8>,
    ghost is_right: { square ≡ key * key },
}

struct Cache(Option<Entry>);

impl Drop for Cache {
    fn drop(&mut self) {
        if let Some(Entry { key: _, square }) = self.0.take() {
            SPARE.replace(Some(Spare(square)));
        }
    }
}

thread_local! {
    #[uses(Global)]
    static SPARE: Option<Spare> = None;

    #[uses(SPARE)]
    static CACHE: Cache = Cache(None);
}

fn boxed(value: u8) -> Box<u8>
    ensures { result ≡ value }
{
    match SPARE.replace(None) {
        Some(Spare(mut spare)) => {
            *spare = value;
            spare
        }
        None => Box::new(value),
    }
}

fn square(key: u8) -> u8
    requires { key < 16 }
    ensures { result ≡ key * key }
{
    let entry = match CACHE.replace(Cache(None)).0.take() {
        Some(hit) if hit.key == key => hit,
        stale => {
            drop(Cache(stale));
            Entry { key, square: boxed(key * key) }
        }
    };
    let square = *entry.square;
    CACHE.replace(Cache(Some(entry)));
    square
}

fn main() -> u8
    ensures { result ≡ 42 }
{
    let (there, here) = thread::join(
        || ensures { result ≡ 24 } { square(4) + square(2) + square(2) },
        || ensures { result ≡ 18 } { square(3) + square(3) },
    );
    there + here
}
