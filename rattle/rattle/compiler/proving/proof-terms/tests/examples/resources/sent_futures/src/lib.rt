// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Futures that may change threads between polls.

use std::cell::Cell;
use std::future::Future;
use std::rc::Rc;

fn sent<T: Send + Drop>(_: T) {}

async fn pause() {}

async fn reads<T>(_value: &T) {
    pause().await;
}

async fn writes<T>(_value: &mut T) {
    pause().await;
}

async fn keeps_a_cell(cell: Cell<u8>) -> u8 {
    cell.set(2);
    pause().await;
    cell.get()
}

async fn counts_in_between(is_skipped: bool) {
    let first = Rc::new(1u8);
    if is_skipped {
        return;
    }
    drop(first);
    pause().await;
    drop(Rc::new(2u8));
}

#[derive(Drop)]
pub struct Connection {
    uses: Cell<u8>,
    name: String,
    buffer: [u8; 4],
}

/// Only the field that it shares has to be `Sync`.
async fn lends_fields(it: &mut Connection) -> u8 {
    it.uses.set(1);
    reads(&it.name).await;
    writes(&mut it.buffer).await;
    it.uses.get()
}

impl Connection {
    fn name(&self) -> &String {
        &self.name
    }
}

/// It shares all of a value that isn't `Sync`, but through a `&mut` that it doesn't keep.
async fn shares_through_a_loan(it: &mut Connection) -> u8 {
    reads((&mut *it).name()).await;
    it.uses.get()
}

pub trait Sink {
    fn put(&mut self, byte: u8);
}

async fn fills(bytes: &mut [u8], sink: &mut (dyn Sink + Send)) -> usize {
    sink.put(1);
    pause().await;
    sink.put(2);
    bytes.len()
}

pub fn plain(it: &mut Connection, bytes: &mut [u8], sink: &mut (dyn Sink + Send)) {
    sent(keeps_a_cell(Cell::new(1)));
    sent(counts_in_between(false));
    sent(lends_fields(it));
    sent(shares_through_a_loan(it));
    sent(fills(bytes, sink));
}

pub fn generic<A: Sync, B: Send>(shared: &A, unique: &mut B) {
    sent(reads(shared));
    sent(writes(unique));
}

pub fn block<T: Send + Drop>(mut value: T) {
    sent(async move { writes(&mut value).await });
}

fn shared<T: Sync>(_: &T) {}

/// The future's rule asks for `Send`, which follows from `Sync` in the logic.
pub fn only_sync<T: Sync>(values: &mut Vec<T>) {
    shared(&writes(values));
}

pub trait Handler {
    fn handle(&self) -> impl Future<Output = u8> + Drop + Send;
}

impl Handler for u8 {
    async fn handle(&self) -> u8 {
        *self
    }
}

/// Its rule needn't ask about the method's future, which its trait declares `Send`.
async fn once<H: Handler>(handler: &H) -> u8 {
    handler.handle().await
}

pub fn handlers<H: Handler + Sync>(handler: &H) {
    sent(once(handler));
    sent(async { once(&1u8).await });
}

pub trait Lend {
    type Item<'a>: Drop + Sync;

    fn lend<'a>(from: &'a u8) -> Self::Item<'a>;
}

/// To the logic, what is `Sync` is `Send` too.
pub async fn holds_item<L: Lend>(from: &u8) {
    let _item = L::lend(from);
    pause().await;
}
