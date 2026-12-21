// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Results whose real types are closures, futures and private types.

#![dialect(Rust)]

use std::future::Future;
use std::rc::Rc;

#[derive(Clone, Copy)]
struct Down(u8);

impl Iterator for Down {
    type Item = u8;

    fn next(&mut self) -> Option<u8> {
        self.0 = self.0.checked_sub(1)?;
        Some(self.0)
    }
}

pub fn down(n: u8) -> impl Iterator<Item = u8> + Clone {
    Down(n)
}

fn half(n: u8) -> u8 {
    n / 2
}

pub fn halves(n: u8) -> impl Iterator<Item = u8> {
    down(n).map(half)
}

pub fn above<'a>(all: &'a [u8], least: &'a u8) -> impl Iterator<Item = &'a u8> {
    all.iter().filter(move |it| **it > *least)
}

pub fn xor(n: u8) -> impl Fn(u8) -> u8 + Copy + Send + Sync {
    move |it| it ^ n
}

pub fn compose<A, B, C>(f: impl Fn(A) -> B, g: impl Fn(B) -> C) -> impl Fn(A) -> C {
    move |it| g(f(it))
}

/// Only its second closure is returned.
pub fn curried(n: u8) -> impl Fn(u8) -> u8 {
    let flip = |it: u8| it ^ 2;
    let mask = flip(n);
    compose(xor(mask), move |it| it | mask)
}

pub fn counter() -> impl FnMut() -> u8 {
    let mut count = 0u8;
    move || {
        count = count.wrapping_add(1);
        count
    }
}

pub fn shared(n: u8) -> impl Fn() -> u8 {
    let it = Rc::new(n);
    move || *it
}

pub fn two() -> (impl Fn() -> u8, impl Clone) {
    (|| 1, 2u8)
}

/// Its closure is in a body that macros expand.
pub fn checked(n: u8) -> impl Fn(u8) -> bool {
    assert!(n != 200);
    move |it| matches!(it, 1 | 2) || it == n
}

async fn private(n: u8) -> u8 {
    n
}

pub fn later(n: u8) -> impl Future<Output = u8> {
    private(n)
}

pub fn block<T>(it: T) -> impl Future<Output = T> {
    async move { it }
}

pub trait Parts {
    fn parts(&self) -> impl Iterator<Item = u8>;

    fn get(&self) -> impl Future<Output = u8>;
}

impl Parts for u8 {
    fn parts(&self) -> impl Iterator<Item = u8> {
        let n = *self;
        down(n).map(move |it| it ^ n)
    }

    fn get(&self) -> impl Future<Output = u8> {
        async move { *self }
    }
}
