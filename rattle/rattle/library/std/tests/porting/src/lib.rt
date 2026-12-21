// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small facts that ported crates rely on.

pub mod consumers;

use std::collections::VecDeque;
use std::ffi::OsStr;
use std::fmt::Formatter;
use std::path::{AsPath, Path};
use std::sync::{Barrier, Condvar, Mutex};

ghost { from Rattle.core.specs.Traits.Clone use IsEquality };
ghost { from native.List use replicate };

pub fn appended(items: &mut Vec<u8>, more: &[u8])
    ensures { items.new ≡ items.old ++ more.now }
{
    items.extend_from_slice(more)
}

pub fn appended_by_hand(mut items: Vec<u8>, more: &[u8]) -> Vec<u8>
    ensures { result ≡ items ++ more.now }
{
    items.extend_from_slice(more);
    items
}

pub fn appended_copies<T: Copy>(items: &mut Vec<T>, more: &[T])
    ensures { items.new ≡ items.old ++ more.now }
{
    items.extend_from_copies(more)
}

pub fn filled_with_copies<T: Copy>(items: &mut Vec<T>, item: T, count: usize)
    ensures { items.new ≡ replicate count item }
{
    items.clear();
    items.resize_with_copies(count, item);
}

pub fn appended_exactly<T: Clone>(items: &mut Vec<T>, more: &[T])
    requires { IsEquality T-Clone.is_clone }
    ensures { items.new ≡ items.old ++ more.now }
{
    items.extend_from_slice(more)
}

pub fn filled_exactly<T: Clone + Drop>(items: &mut Vec<T>, item: T, count: usize)
    requires { IsEquality T-Clone.is_clone }
    ensures { items.new ≡ replicate count item }
{
    items.clear();
    items.resize(count, item);
}

/// `Copy` brings the type's own `Clone`, so this needs the same premise.
pub fn refilled<T: Copy>(items: &mut Vec<T>, item: T, count: usize)
    requires { IsEquality T-Clone.is_clone }
    ensures { items.new ≡ replicate count item }
{
    items.clear();
    items.resize(count, item);
}

#[derive(Clone, Copy)]
pub struct Point {
    pub x: u32,
    pub y: u32,
}

pub fn appended_points(items: &mut Vec<Point>, more: &[Point])
    ensures { items.new ≡ items.old ++ more.now }
{
    appended_exactly(items, more)
}

#[never_panics]
pub fn padded(bytes: &mut Vec<u8>, count: usize)
    ensures { bytes.new ≡ bytes.old ++ replicate count 0 }
{
    bytes.reserve(count);
    bytes.resize(bytes.len() + count, 0);
}

#[never_panics]
pub fn reserved_len(text: &mut String, more: usize) -> Option<usize> {
    text.try_reserve(more).ok()?;
    Some(text.len() + more)
}

pub fn needs_no_drop<T>() {
    VecDeque::<T>::with_capacity(4).destroy_empty()
}

pub fn is_decorated(f: &Formatter<'_>) -> bool
    ensures { f.now.is_plain ≡ true → result ≡ false }
{
    f.alternate() || f.sign_plus() || f.width().is_some() || f.precision().is_some()
}

pub fn has_no_characters(text: &str) -> bool
    ensures { result ≡ true → text.now ≡ [] }
{
    text.chars().next().is_none()
}

pub fn first_width(bytes: &[u8]) -> usize
    ensures { result ≤ length bytes.now }
{
    match std::str::first_char(bytes) {
        Ok(first) => first.len_utf8(),
        Err(_) => 0,
    }
}

pub fn through_a_path(bytes: &[u8]) -> Vec<u8>
    ensures { result ≡ bytes.now }
{
    Path::new(OsStr::from_bytes(bytes)).to_path()
}

#[never_panics]
pub fn waits(mutex: &Mutex<bool>, changed: &Condvar, barrier: &Barrier) {
    let guard = changed.wait(mutex.lock());
    changed.wait_while(guard, |is_ready| !*is_ready);
    barrier.wait();
}
