// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn` that leaves an associated type open, or whose trait bounds its other types.

pub trait Heavy: Clone + Drop {
    fn weight(&self) -> u8
        ensures { result < 10 };
}

pub trait Source: Drop {
    type Item: Heavy;

    fn size(&self) -> u8;

    fn take(&self) -> Self::Item;

    fn all(&self) -> Vec<Self::Item>;

    fn put(&self, item: Self::Item) -> bool;
}

/// This method doesn't need the `dyn` opened.
pub fn size(source: &dyn Source) -> u8 {
    source.size()
}

pub fn weigh(source: &dyn Source) -> u8
    ensures { result ≤ 10 }
{
    let item = source.take();
    source.put(item.clone());
    item.weight() + 1
}

pub fn count(source: Box<dyn Source>) -> usize {
    source.all().len()
}

pub fn any_source<S: Source + Send + 'static>(source: S) -> Box<dyn Source>
where
    S::Item: Send,
{
    Box::new(source)
}

// The hidden type's own has a lifetime, or is generic.

pub trait Peek {
    type View;

    fn peek(&self) -> Self::View;
}

pub struct Lent<'a, T>(&'a T);

impl<'a, T> Peek for Lent<'a, T> {
    type View = &'a T;

    fn peek(&self) -> &'a T {
        self.0
    }
}

pub fn hide<'b, 'a: 'b, T: 'a>(lent: &'b Lent<'a, T>) -> &'b (dyn Peek + 'a) {
    lent
}

// One type is given, and another is left open. Each has a bound, and so does the parameter.

pub trait Convert<T: Drop> {
    type Middle: Drop;
    type Output: Drop;

    fn start(&self, value: T) -> Self::Middle;

    fn finish(&self, middle: Self::Middle) -> Self::Output;

    final fn convert(&self, value: T) -> Self::Output {
        self.finish(self.start(value))
    }
}

pub fn convert(converter: &dyn Convert<u8, Output = bool>) -> bool {
    converter.start(0);
    converter.convert(1)
}

#[derive(Drop)]
pub struct IsZero;

impl Convert<u8> for IsZero {
    type Middle = Box<u8>;
    type Output = bool;

    fn start(&self, value: u8) -> Box<u8> {
        Box::new(value)
    }

    fn finish(&self, middle: Box<u8>) -> bool {
        *middle == 0
    }
}

pub fn one_is_zero() -> bool {
    convert(&IsZero)
}

// A clause relates two values of an open type.

pub trait Ticket {
    type Item;

    ghost number: { Self-Item → ℕ };

    fn renew(&self, item: Self::Item) -> Self::Item
        ensures { number result ≡ number item };
}

impl Ticket for IsZero {
    type Item = u8;

    ghost number = { λ it. it };

    fn renew(&self, item: u8) -> u8 {
        item
    }
}

pub fn take_ticket(ticket: &dyn Ticket) {}

pub fn give_ticket() {
    take_ticket(&IsZero)
}
