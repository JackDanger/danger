// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Marks in a program's source, for the tracer.
//!
//! Each is a call of a function that does nothing. The tracer adds its probes to those functions,
//! in a copy of the executable.

#![total]

use core::hint::black_box;

/// A zone that ends when this is dropped, which has to be on the same thread.
pub struct Zone {
    name: &'static str,
}

impl Drop for Zone {
    #[inline]
    fn drop(&mut self) {
        end(black_box(self.name));
    }
}

/// Starts a zone, which is a phase too.
#[inline]
pub fn zone(name: &'static str) -> Zone {
    begin(black_box(name));
    Zone { name }
}

/// Says what the innermost zone works on, such as a file. The zones in it inherit that.
#[inline]
pub fn label(text: &str) {
    set_label(black_box(text));
}

/// Adds to a counter.
#[inline]
pub fn count(name: &str, amount: u64) {
    add(black_box(name), black_box(amount));
}

#[inline(never)]
fn begin(name: &str) {
    black_box(name);
}

#[inline(never)]
fn end(name: &str) {
    black_box(name);
}

#[inline(never)]
fn set_label(text: &str) {
    black_box(text);
}

#[inline(never)]
fn add(name: &str, amount: u64) {
    black_box(name);
    black_box(amount);
}
