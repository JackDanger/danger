// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each way to pass on a bound `Drop` also passes on whether the drop does anything.

#[derive(Drop)]
struct Owner(Box<u8>);

#[total]
fn shorten<T: Drop>(mut all: Vec<T>) -> usize {
    all.truncate(1);
    all.len()
}

// ---- A trait's generic method

trait Sink {
    fn take<T: Drop>(&self, all: Vec<T>) -> usize;

    fn take_again<T: Drop>(&self, all: Vec<T>) -> usize {
        self.take(all)
    }
}

struct Shortener;

impl Sink for Shortener {
    fn take<T: Drop>(&self, all: Vec<T>) -> usize {
        shorten(all)
    }
}

fn through<S: Sink, T: Drop>(sink: &S, all: Vec<T>) -> usize {
    sink.take_again(all)
}

// ---- A closure

fn of_closures(held: Box<u8>, plain: u8) -> usize {
    let owning = move |x: u8| x & *held;
    let copied = move |x: u8| x & plain;
    through(&Shortener, vec![owning]) & Shortener.take(vec![copied, copied])
}

fn in_closure<T: Drop>(all: Vec<T>) -> usize {
    let run = move || shorten(all);
    run()
}

// ---- A supertrait, also of an object

trait Sided: Drop {
    fn sides(&self) -> u8;

    final fn spend(self) -> usize {
        shorten(vec![self])
    }
}

impl Sided for Owner {
    fn sides(&self) -> u8 {
        *self.0
    }
}

impl Sided for u8 {
    fn sides(&self) -> u8 {
        *self
    }
}

fn of_sided<T: Sided>(all: Vec<T>) -> usize {
    shorten(all)
}

fn of_objects(all: Vec<Box<dyn Sided>>) -> usize {
    shorten(all)
}

fn sides_of(object: Box<dyn Sided>) -> u8 {
    object.sides()
}

fn spend_opened(object: Box<dyn Sided>) -> usize {
    object.spend()
}

// ---- A hidden type

fn hidden<T: Drop>(value: T) -> impl Drop {
    value
}

fn hidden_sided<T: Sided>(value: T) -> impl Sided {
    value
}

async fn later<T: Drop>(all: Vec<T>) -> usize {
    shorten(all)
}

fn main() -> u8 {
    let objects: Vec<Box<dyn Sided>> = vec![Box::new(1u8), Box::new(Owner(Box::new(2)))];
    let all = through(&Shortener, vec![1u8, 2])
        & through(&Shortener, vec![Owner(Box::new(1)), Owner(Box::new(2))])
        & of_closures(Box::new(1), 2)
        & in_closure(vec![(1u8, Box::new(2u8))])
        & of_sided(vec![1u8, 2])
        & of_sided(vec![Owner(Box::new(1))])
        & of_objects(objects)
        & spend_opened(Box::new(Owner(Box::new(1))))
        & spend_opened(Box::new(1u8))
        & shorten(vec![hidden(1u8), hidden(2u8)])
        & shorten(vec![hidden(Box::new(1u8))])
        & of_sided(vec![hidden_sided(1u8)])
        & shorten(vec![later(vec![1u8])]);
    if all == 1 && sides_of(Box::new(1u8)) == 1 { 0 } else { 1 }
}
