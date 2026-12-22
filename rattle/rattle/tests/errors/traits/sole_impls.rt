// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// In each of these, only one default impl holds, but it doesn't decide a type.

#![dialect(Rust)]

use std::fmt::Display;

trait Take<X> {
    fn take_one(&self, _: X) {}
}

impl<T: Display> Take<i32> for (T,) {}

impl<T> Take<u8> for (T,) {}

// The library could gain the impl that the first needs.
fn by_missing_impl() {
    ("text".lines(),).take_one(1);
}

trait Shape {}

struct Dot;

impl Shape for Dot {}

// This box could be of a `dyn`.
fn by_sized_form() -> Box<dyn Shape> {
    let boxed: Box<_> = Dot.into();
    boxed
}

impl Take<Option<u8>> for Dot {}

// This one is fine.
fn by_default() {
    Dot.take_one(None);
}

mod names {
    use super::{Dot, Take};

    pub impl Take<Option<bool>> for Dot as Flags {}
}

mod importer {
    use super::names::Flags;
    use super::{Dot, Take};

    fn by_named_impl() {
        Dot.take_one(None);
    }
}

impl<T: Send> Take<i32> for [T; 1] {}

impl<T> Take<u8> for [T; 1] {}

fn hidden() -> impl Shape {
    Dot
}

// The hidden type is `Send`, though that isn't promised. So both hold, and this is accepted.
fn by_hidden_marker() {
    [hidden()].take_one(1);
}

// The bound suggests both operands' types.
fn by_bound_on_operator<T: From<u8>>() where f32: std::ops::Mul<T, Output = f32> {
    let _ = 0.1 * 3u8.into();
}

trait Tree {}

impl<L, R> Tree for Option<(L, R)> where Option<L>: Tree, Option<R>: Tree {}

fn plant<T: Tree>() {}

// Each use of the impl leads to two more.
fn without_end() {
    plant::<Option<_>>();
}

impl PartialEq<Dot> for u8 {
    fn eq(&self, _: &Dot) -> bool {
        false
    }
}

// The bound suggests that the right operand is a `T`.
fn by_bound_on_comparison<T: Default>(byte: u8) -> bool where u8: PartialEq<T> {
    byte == Default::default()
}
