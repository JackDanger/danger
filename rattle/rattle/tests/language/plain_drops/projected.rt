// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The same where a type has a bound's associated type in it, or is hidden by a `dyn`.

fn shorten<T: Drop>(mut all: Vec<T>) -> usize {
    all.truncate(1);
    all.len()
}

trait Source {
    type Item: Drop;

    fn make(&self) -> Self::Item;
}

impl Source for u8 {
    type Item = Box<u8>;

    fn make(&self) -> Box<u8> {
        Box::new(*self)
    }
}

fn of_closure<S: Source>(source: &S) -> usize {
    let item = source.make();
    shorten(vec![move || item])
}

fn of_block<S: Source>(source: &S) -> usize {
    let item = source.make();
    shorten(vec![async move { item }])
}

async fn later<S: Source>(item: S::Item) -> S::Item {
    item
}

fn of_future<S: Source>(source: &S) -> usize {
    shorten(vec![later::<S>(source.make())])
}

trait Sink {
    fn take<T: Drop>(&self, value: T) -> usize;
}

impl Sink for u8 {
    fn take<T: Drop>(&self, value: T) -> usize {
        shorten(vec![value])
    }
}

trait Twin: Drop {
    fn twin(&self) -> Self;
}

impl Twin for Box<u8> {
    fn twin(&self) -> Box<u8> {
        Box::new(**self)
    }
}

fn of_hidden<S: Sink>(sink: &S, object: &dyn Twin) -> usize {
    sink.take(object.twin())
}

fn boxed_again(object: &dyn Twin) -> Box<dyn Twin + '_> {
    Box::new(object.twin())
}

fn main() -> u8 {
    let object = Box::new(1u8);
    let all = of_closure(&1u8)
        & of_block(&1u8)
        & of_future(&1u8)
        & of_hidden(&1u8, &object)
        & shorten(vec![boxed_again(&object)]);
    if all == 1 { 0 } else { 1 }
}
