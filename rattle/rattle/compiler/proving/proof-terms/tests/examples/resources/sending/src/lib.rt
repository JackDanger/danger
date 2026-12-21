// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Send` and `Sync` bounds, and types that are neither.
#![dialect(Rust)]

use std::cell::Cell;
use std::collections::HashMap;
use std::iter::Enumerate;
use std::marker::PhantomData;
use std::rc::Rc;
use std::str::Chars;
use std::sync::{Arc, Mutex};
use std::thread;

fn sent<T: Send>(_: &T) {}

fn shared<T: Sync>(_: &T) {}

pub fn built_in(bytes: &[u8], more: &mut [u8], text: &str, pointer: fn(Rc<u8>)) {
    sent(&(bytes, text, pointer, ['a', 'b'], ()));
    shared(&more);
}

pub enum List<T> {
    Empty,
    Link(T, Box<List<T>>),
}

/// Its parameters need different bounds.
pub struct Worker<'a, A, B>(&'a A, B);

pub fn generic<A: Sync, B: Send>(worker: &mut Worker<'_, A, B>, list: Option<List<B>>) {
    sent(&(worker, list, PhantomData::<B>));
}

pub fn associated<I: Iterator>(item: &I::Item)
where
    I::Item: Send,
{
    sent(item);
}

pub struct Lookahead<I: Iterator>(I, Option<I::Item>);

/// Each of these holds an item too, which none of its fields names.
pub struct Parser<I: Iterator>(Lookahead<I>);

pub struct Letters<I: Iterator<Item = char>>(Parser<I>);

pub struct Lexer<'a>(Parser<Enumerate<Chars<'a>>>);

pub fn held_items<I: Iterator + Send>(any: &Parser<I>, a: &Letters<Chars<'_>>, b: &Lexer<'_>)
where
    I::Item: Send,
{
    sent(any);
    sent(a);
    shared(b);
}

/// In these, the field's `Iterator` is part of another bound.
pub struct Reversed<I: DoubleEndedIterator>(Lookahead<I>);

pub struct Reader<C: IntoIterator>(Lookahead<C::IntoIter>);

pub fn by_other_bounds(reversed: &Reversed<Chars<'_>>, reader: &Reader<Vec<u8>>) {
    sent(reversed);
    shared(reader);
}

pub struct Lasting<T>(*mut T);

unsafe impl<T: Copy + Send + 'static> Send for Lasting<T> {}

pub struct Guard<'a, T>(*mut T, PhantomData<&'a mut T>);

unsafe impl<'a, T: Send + 'a> Send for Guard<'a, T> {}

/// Its fields' impls ask more than a marker.
pub struct Session<'a, T>(Lasting<T>, Guard<'a, T>);

pub struct Sessions<'a>(Vec<Session<'a, u8>>);

pub fn by_written_impls<T: Copy + Send + 'static>(one: &Session<'_, T>, all: &Sessions<'_>) {
    sent(one);
    sent(all);
}

pub fn of_the_library(names: &HashMap<String, Vec<u8>>, count: &Arc<Mutex<Cell<u8>>>) {
    sent(names);
    shared(count);
}

pub fn move_a_cell() -> u8 {
    let cell = Cell::new(1);
    cell.set(2);
    thread::spawn(move || cell.replace(3)).join().unwrap()
}

pub trait Reset {
    fn reset(&self);
}

struct Counter(Rc<Cell<u8>>);

impl Reset for Counter {
    fn reset(&self) {
        self.0.set(0);
    }
}

pub fn in_a_dyn(count: Rc<Cell<u8>>) -> Box<dyn Reset> {
    Box::new(Counter(count))
}

fn fresh() -> Rc<u8> {
    Rc::new(3)
}

fn run<R, F: FnOnce() -> R + Send>(work: F) -> R {
    work()
}

pub fn from_code_that_is_sent() -> Rc<u8> {
    let pointer: fn() -> Rc<u8> = fresh;
    run(pointer)
}

pub fn in_a_closure(number: Rc<u8>) -> impl Fn() -> u8 {
    move || *number
}

async fn pause() {}

pub async fn across_an_await() -> u8 {
    let kept = fresh();
    pause().await;
    *kept
}

fn call(work: &mut dyn FnMut() -> u8) -> u8 {
    work()
}

/// `F` needn't be `Send`.
pub fn lend<F: FnMut() -> u8>(mut work: F) -> u8 {
    call(&mut work)
}
