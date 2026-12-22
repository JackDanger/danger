// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A lending iterator, and a key that is compared with a borrowed form of itself.

pub trait Weigh {
    ghost weight: { Self → ℕ } = { λ _. 0 };

    fn weigh(&self) -> u8
        ensures { result ≡ weight self.now };
}

pub trait Lend {
    type Item<'a>: Weigh + Drop where Self: 'a;

    fn next<'a>(&'a mut self) -> Option<Self::Item<'a>>;
}

pub fn total<L: Lend + Drop>(mut items: L) -> u8 {
    let mut sum = 0;
    while let Some(item) = items.next() {
        sum ^= item.weigh();
    }
    sum
}

pub trait View {
    type Of<'a>: Weigh + Copy;

    fn view<'a>(byte: &'a u8) -> Self::Of<'a>
        ensures { Self-Of-Weigh.weight result ≡ byte.now };
}

pub fn weigh_as<V: View>(byte: u8) -> u8
    ensures { result ≡ byte }
{
    weigh_any(V::view(&byte))
}

fn weigh_any<T: Weigh + Copy>(it: T) -> u8
    ensures { result ≡ T-Weigh.weight it }
{
    it.weigh()
}

pub trait Query: Copy {
    type At<'a>: PartialEq + Copy where Self: 'a;

    fn shorten<'a>(self) -> Self::At<'a> where Self: 'a;
}

pub trait Borrow<Q: Query> {
    fn borrow<'a>(&'a self) -> Q::At<'a> where Q: 'a;
}

pub fn is_match<K: Borrow<Q>, Q: Query>(key: &K, query: Q) -> bool {
    key.borrow() == query.shorten()
}

/// It only inherits `At`, and the bound below fixes its witness to an impl.
pub trait Scalar: Query {}

impl Query for u8 {
    type At<'a> = u8;

    fn shorten<'a>(self) -> u8 where Self: 'a {
        self
    }
}

impl Scalar for u8 {}

pub trait Accept<Q: Scalar> {
    fn accept<'a>(&self, query: Q::At<'a>) -> bool where Q: 'a;
}

pub fn accepts_one<A: Accept<u8>>(it: &A) -> bool {
    it.accept(1)
}
