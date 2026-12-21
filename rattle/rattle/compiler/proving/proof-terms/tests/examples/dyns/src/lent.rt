// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reborrowing a `&mut dyn`, wherever it is. Its lender learns the last value.

use crate::Cell;

pub fn set_then_get(cell: &mut dyn Cell, to: u8) -> u8
    ensures same { result ≡ to }
    ensures kept { dyn-Cell.value cell.new ≡ to }
{
    cell.set(to);
    cell.get()
}

pub fn leave_alone(cell: &mut dyn Cell)
    ensures { cell.new ≡ cell.old }
{}

pub fn leave_both(cells: (&mut dyn Cell, &mut dyn Cell))
    ensures { cells.1.new ≡ cells.1.old }
{}

pub trait Sink {
    fn put(&mut self, byte: u8);

    fn last(&self) -> &u8;
}

pub struct Writer<'a> {
    sink: &'a mut dyn Sink,
    source: &'a dyn Sink,
}

impl<'a> Writer<'a> {
    pub fn last(&self) -> &u8 {
        self.sink.last()
    }

    pub fn catch_up(&mut self) {
        while *self.sink.last() < *self.source.last() {
            self.sink.put(*self.source.last());
        }
    }

    pub fn redirect(&mut self, other: &'a mut dyn Sink) {
        let last = self.sink.last();
        self.sink = other;
        self.sink.put(*last);
    }
}

pub fn is_steady(sink: &mut dyn Sink) -> bool {
    let (first, second) = (sink.last(), sink.last());
    *first == *second
}

pub fn fail_over<'a>(mut sink: &'a mut dyn Sink, mut spare: Option<&'a mut dyn Sink>) {
    for byte in 0..9 {
        if let Some(next) = spare.take() {
            sink = next;
        }
        sink.put(byte);
    }
}

async fn pause() {}

async fn put_slowly(sink: &mut dyn Sink) {
    sink.put(1);
    pause().await;
    sink.put(2);
}
