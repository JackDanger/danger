// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// In each of these, both impls may hold for some type.

#![dialect(Rust)]

use lookup::{Keeps, Sealed};

trait Items {}
trait Lookup {}

impl<S: Items> Lookup for S {}

struct Listed;
struct Some<T>(T);
struct Borrows<'a>(&'a u8);
struct Based;

trait Base {}

impl<T: Base> Items for (T,) {}
impl Base for Based {}
impl Items for Listed {}
impl Items for Some<u8> {}
impl Items for Borrows<'static> {}

impl Lookup for Listed {}
impl<T> Lookup for Some<T> {}
impl<'a> Lookup for Borrows<'a> {}
impl Lookup for (Based,) {}

// A crate that depends on this one may implement `Items` for these.
impl<T> Lookup for &T {}
impl<T> Lookup for Box<T> {}

trait Has<X> {}
trait Gets<X> {}

impl<X, S: Has<X>> Gets<X> for S {}
impl<X> Gets<X> for Listed {}

// A later version of the library may implement `Display`.
trait Shown {}

impl<T: std::fmt::Display> Shown for T {}
impl Shown for Vec<u8> {}

trait Object: std::fmt::Display {}

impl Shown for &dyn Object {}

// The impls that meet these bounds are private to the library.
#[derive(Clone)]
struct Cloned;

impl Sealed for Cloned {}
impl<T> Keeps<Listed> for Vec<T> {}

trait Sent {}

struct Pointer(*const u8);

impl<T: Send> Sent for T {}
impl Sent for Pointer {}

trait Called {}

impl<F: Fn()> Called for F {}
impl Called for Box<dyn Fn()> {}

trait Converted {}

impl From<Listed> for u8 {
    fn from(_: Listed) -> u8 {
        0
    }
}

impl<T: Into<u8>> Converted for T {}
impl Converted for Listed {}

fn main() {}
