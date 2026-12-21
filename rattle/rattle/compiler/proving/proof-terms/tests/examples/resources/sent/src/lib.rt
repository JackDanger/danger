// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types whose rules for `Send` and `Sync` follow from their fields.

use core::cell::Cell;
use core::marker::PhantomData;

pub trait Job: Send + Drop {
    fn run(&self) -> u8;
}

pub trait Shape {
    fn sides(&self) -> u8;
}

pub struct Worker<'a, A, B>(&'a A, B);

pub struct Mixed<'a, T, const N: usize> {
    pair: (u8, T),
    each: [T; N],
    some: &'a [T],
    more: &'a mut [T],
    one: &'a mut T,
    text: &'a str,
    real: f64,
    letter: char,
    nothing: (),
    callback: fn(T) -> T,
    counted: Cell<usize>,
}

pub enum Tree<T> {
    Leaf(T),
    Both(Box<Tree<T>>, Vec<Forest<T>>),
}

pub struct Forest<T>(Option<Tree<T>>);

pub struct Objects<'a> {
    sent: Box<dyn Shape + Send + Drop>,
    shared: &'a (dyn Shape + Sync),
    job: Box<dyn Job>,
}

pub struct Plain<'a>(&'a dyn Shape);

pub struct Peeked<I: Iterator>(I, Option<I::Item>);

pub struct Stuck(Result<u8, !>);

struct Raw<T>(*mut T, T, PhantomData<*const T>);

pub struct Wrapped<T>(Raw<T>);

unsafe impl<T: Send> Send for Wrapped<T> {}

fn sent<T: Send>(it: T) -> T {
    it
}

pub fn worker<'a>(it: Worker<'a, u8, Cell<u8>>) -> Worker<'a, u8, Cell<u8>> {
    sent(it)
}

pub fn mixed<'a, T: Send + Sync>(it: Mixed<'a, T, 2>) -> Mixed<'a, T, 2> {
    sent(it)
}

pub fn tree<T: Send>(it: Tree<T>) -> Tree<T> {
    sent(it)
}

pub fn objects<'a>(it: Objects<'a>) -> Objects<'a> {
    sent(it)
}

pub fn wrapped(it: Wrapped<Cell<u8>>) -> Wrapped<Cell<u8>> {
    sent(it)
}

pub fn closure(first: u8, second: &u8) -> u8 {
    let inner = move || first ^ *second;
    let outer = sent(move || inner());
    outer()
}

/// A capture's parameter comes after its function's bounds.
pub fn captured<I: Iterator>(it: I::Item) -> I::Item
where
    I::Item: Send + Drop,
{
    let give = sent(move || it);
    give()
}

pub fn peeked<I: Iterator + Send>(it: Peeked<I>) -> Peeked<I>
where
    I::Item: Send,
{
    sent(it)
}

pub fn peeked_range(it: Peeked<core::ops::Range<u8>>) -> Peeked<core::ops::Range<u8>> {
    sent(it)
}

/// Only its own crate knows what a `String` owns.
pub struct Titled(String);

pub fn titled(it: Titled) -> Titled {
    sent(it)
}

pub fn boxed<T>(it: Box<T>) -> Box<T>
where
    Box<T>: Send,
{
    sent(it)
}
