// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each function's name says what leads to it.

trait Speak {
    fn speak(&self) -> u8;
}

struct Plain;

impl Speak for Plain {
    fn speak(&self) -> u8 {
        by_method()
    }
}

static POINTER: fn() -> u8 = by_static;

static UNNAMED: fn() -> u8 = by_unnamed_static;

static OBJECT: &(dyn Speak + Sync) = &Plain;

#[inline(never)]
fn by_method() -> u8 {
    1
}

#[inline(never)]
fn by_static() -> u8 {
    3
}

#[inline(never)]
fn by_unnamed_static() -> u8 {
    8
}

#[inline(never)]
fn by_pointer() -> u8 {
    4
}

#[inline(never)]
fn by_instance() -> u8 {
    5
}

#[inline(never)]
fn by_import() -> u8 {
    by_imported_code()
}

#[inline(never)]
fn by_imported_code() -> u8 {
    6
}

#[inline(never)]
fn unused() -> u8 {
    by_unused_code()
}

#[inline(never)]
fn by_unused_code() -> u8 {
    7
}

#[inline(never)]
fn call(function: fn() -> u8) -> u8 {
    function()
}

#[inline(never)]
fn generic<T>(_it: &T) -> u8 {
    by_instance()
}

fn main() -> u8 {
    POINTER() + OBJECT.speak() + call(by_pointer) + generic(&0u16)
}
