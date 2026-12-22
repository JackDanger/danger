// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Threads that race to build tables use as many bytes as one thread does.

use core::mem::size_of;
use std::thread;

struct Left<T>(u8, T);

struct Right<T>(u8, T);

/// Builds 2^levels types and functions.
fn build<T>(levels: u8) -> usize {
    if levels == 0 {
        return size_of::<Option<T>>();
    }
    build::<Left<T>>(levels - 1) + build::<Right<T>>(levels - 1)
}

/// Starts 2^doublings threads either way, since that takes tables too.
fn on_threads<T>(doublings: u8, first_builds: bool, others_build: bool) {
    if doublings > 0 {
        thread::join(
            || on_threads::<T>(doublings - 1, first_builds, others_build),
            || on_threads::<T>(doublings - 1, others_build, others_build),
        );
    } else if first_builds {
        build::<T>(12);
    }
}

fn marker<T>() {}

/// Makes a new descriptor, which goes at the cache's end, and gives its address.
#[inline(never)]
fn end_of_cache<T>() -> usize {
    let pointer: fn() = marker::<T>;
    unsafe { core::ptr::read(&pointer as *const fn() as *const usize) }
}

#[inline(never)]
fn bytes_for<T>(races: bool) -> usize {
    let before = end_of_cache::<[T; 1]>();
    on_threads::<T>(3, true, races);
    end_of_cache::<[T; 2]>() - before
}

/// Fuel doesn't specialize a `dyn`'s generic method, so every `T` needs the same tables.
trait Measure {
    fn bytes_for<T>(&self, races: bool) -> usize;
}

impl Measure for () {
    fn bytes_for<T>(&self, races: bool) -> usize {
        bytes_for::<T>(races)
    }
}

#[inline(never)]
fn measure() -> &'static dyn Measure {
    &()
}

fn main() -> u8 {
    // The first run also builds the tables that all of them share.
    measure().bytes_for::<[u8; 3]>(false);

    let alone = measure().bytes_for::<u8>(false);
    let racing = measure().bytes_for::<i8>(true);
    if alone < 1 << 20 || alone > 1 << 24 {
        return 1;
    }
    if racing == alone { 0 } else { 2 }
}
