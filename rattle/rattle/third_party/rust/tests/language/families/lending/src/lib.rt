// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

//! Traits with generic associated types, and generic code that is compiled before any impl of them.

#![dialect(Rust)]

pub mod linear;

// A lending iterator

pub trait Lend {
    type Item<'a> where Self: 'a;

    fn next(&mut self) -> Option<Self::Item<'_>>;

    fn nth(&mut self, count: u8) -> Option<Self::Item<'_>> {
        for _ in 0..count {
            self.next();
        }
        self.next()
    }
}

pub struct Zip<A, B>(pub A, pub B);

impl<A: Lend, B: Lend> Lend for Zip<A, B> {
    type Item<'a> = (A::Item<'a>, B::Item<'a>) where Self: 'a;

    fn next(&mut self) -> Option<Self::Item<'_>> {
        Some((self.0.next()?, self.1.next()?))
    }
}

pub fn for_each<L: Lend, F: FnMut(L::Item<'_>)>(mut items: L, mut action: F) {
    while let Some(item) = items.next() {
        action(item);
    }
}

pub fn count<L: Lend>(mut items: L) -> u8 {
    count_hidden::<L>(&mut items)
}

fn count_hidden<L: Lend>(items: &mut dyn for<'a> Lend<Item<'a> = L::Item<'a>>) -> u8 {
    let mut count = 0;
    while let Some(_) = items.next() {
        count += 1;
    }
    count
}

// A bound on one that names another

pub trait Iterable {
    type Item<'a> where Self: 'a;
    type Iter<'a>: Iterator<Item = Self::Item<'a>> where Self: 'a;

    fn iter(&self) -> Self::Iter<'_>;
}

pub fn last<C: Iterable>(collection: &C) -> Option<C::Item<'_>> {
    let mut latest = None;
    for item in collection.iter() {
        latest = Some(item);
    }
    latest
}

// A borrowed form of a key, whose type two bounds both reach

pub trait Query: Copy {
    type At<'a>: PartialEq where Self: 'a;

    fn shorten<'a>(self) -> Self::At<'a> where Self: 'a;
}

pub trait Borrow<Q: Query> {
    fn borrow<'a>(&'a self) -> Q::At<'a> where Q: 'a;
}

pub fn matches_key<K: Borrow<Q>, Q: Query>(key: &K, query: Q) -> bool {
    key.borrow() == query.shorten()
}

// A method that gives a plain type of a trait that also has a generic one

pub trait Tagging {
    type Tag;
    type Of<T>;
}

pub struct Tag<F: Tagging>(pub F::Tag);

impl<F: Tagging> Tag<F> {
    pub fn is_byte(&self) -> bool where F: Tagging<Tag = u8> {
        true
    }
}

// A family of types

pub trait Family {
    type Of<T>;

    fn wrap<T>(&self, value: T) -> Self::Of<T>;

    fn get<'a, T>(&self, wrapped: &'a Self::Of<T>) -> &'a T;
}

pub struct Node<F: Family, T> {
    value: T,
    next: Option<F::Of<Node<F, T>>>,
}

pub fn count_down<F: Family>(family: &F, value: u8) -> Node<F, u8> {
    let next = if value == 0 { None } else { Some(family.wrap(count_down(family, value - 1))) };
    Node { value, next }
}

pub fn sum<F: Family>(family: &F, node: &Node<F, u8>) -> u8 {
    match &node.next {
        Some(next) => node.value + sum(family, family.get(next)),
        None => node.value,
    }
}

pub fn wrap_twice<F: Family, T>(family: &F, value: T) -> F::Of<F::Of<T>> {
    family.wrap(family.wrap(value))
}

pub fn round_trip<T: Copy, W>(family: &dyn Family<Of<T> = W>, value: T) -> T {
    *family.get(&family.wrap(value))
}
