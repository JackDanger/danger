// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type with no impl of `Send` or `Sync` still owes the goal of those that its fields give it.

use core::marker::Owns;
use std::cell::Cell;

pub struct Token<T>(Cell<T>);

unsafe impl<T> Owns for Token<T> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.as_a_cell Self-mir T-name };
}

/// It is `Send` if an associated type is.
pub struct Next<I: Iterator>(Cell<I::Item>);

unsafe impl<I: Iterator> Owns for Next<I> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.as_a_cell Self-mir I-Item-name };
}

fn sent<T: Send>(it: T) -> T {
    it
}

pub fn send_next(it: Next<std::ops::Range<u8>>) -> Next<std::ops::Range<u8>> {
    sent(it)
}

pub trait Backend {
    type Connection: Send + Sync;
}

pub struct Pool<B: Backend>(Vec<B::Connection>);

/// It is `Send` and `Sync` by its own bound.
pub struct Server<B: Backend>(Pool<B>);

pub struct Batch<T>(Vec<T>, *mut u8);

unsafe impl<T> Send for Batch<T> where Vec<T>: Send {}

pub trait Spread {
    fn written(&self) -> u8
    where
        Self: Sync;

    fn inherited(&self) -> u8
    where
        Self: Sync,
    {
        0
    }
}

/// It implements a trait whose methods it can never call.
pub struct Local(Cell<u8>);

impl Spread for Local {
    fn written(&self) -> u8
    where
        Self: Sync,
    {
        1
    }
}

/// The same, though it is `Sync` at other arguments.
pub struct Session<B: Backend, T>(Pool<B>, T);

impl<B: Backend> Spread for Session<B, Cell<u8>> {
    fn written(&self) -> u8
    where
        Self: Sync,
    {
        2
    }
}

pub trait Combines<T> {
    type Of;
}

/// Its `dyn` lists no other supertrait.
pub trait Shared: Combines<Self, Of = u8> + Sync {}

impl Spread for Box<dyn Shared> {
    fn written(&self) -> u8
    where
        Self: Sync,
    {
        2
    }
}

pub fn by_a_supertrait(shared: &Box<dyn Shared>) -> u8 {
    shared.written()
}

pub trait Unshared {}

impl Spread for Box<dyn Unshared> {
    fn written(&self) -> u8
    where
        Self: Sync,
    {
        3
    }
}
