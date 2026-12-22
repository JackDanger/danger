// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// These rest on named impls, linear types, `Clone` by copying and a written `Fn`.

trait Key {}

#[keyed_by(Key)]
struct Set<T: Key>(T);

struct Point;

impl Key for Point as Named {}

trait Items {}
trait Other {}
trait Held<X> {}

impl<T: Key> Items for Set<T> {}
impl Other for Set<Named> {}

// Both hold for `Set<Named>`, though `Point` has no default impl.
impl<T: Key> Held<T> for Set<T> {}
impl<S: Items + Other> Held<Point> for S {}

struct Copied<T>(*const T);

impl<T> Copy for Copied<T> {}

impl<T: Clone> Clone for Copied<T> {
    fn clone(&self) -> Self {
        Copied(self.0)
    }
}

trait Cloned {}

// Code with the bound `T: Copy` takes the first.
impl<T: Clone> Cloned for T {}
impl Cloned for Copied<Point> {}

trait Dropped {}

impl<T: Drop> Dropped for T {}
impl Dropped for Point {}

trait Called {}

impl<F: Fn(u8) -> u8> Called for F {}
impl<T> Called for callable::Callable<T> {}

fn main() {}
