// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Making a `dyn` whose methods name `Self` outside their receivers.

pub trait Tree: Clone + Drop {
    fn leaf() -> Self;

    fn children(&self) -> Vec<Self>;

    fn is_same(&self, other: &Self) -> bool;

    fn into_root(self) -> bool;
}

impl Tree for bool {
    fn leaf() -> bool {
        false
    }

    fn children(&self) -> Vec<bool> {
        Vec::new()
    }

    fn is_same(&self, other: &bool) -> bool {
        *self == *other
    }

    fn into_root(self) -> bool {
        self
    }
}

pub fn known_tree(tree: &bool) -> &dyn Tree {
    tree
}

pub fn any_tree<T: Tree + 'static>(tree: T) -> Box<dyn Tree> {
    Box::new(tree)
}

// `Self` is beside a generic type, and inside a function pointer and another such `dyn`.

pub trait Visitor<U> {
    fn next(&self, visited: &U) -> Option<Self>;
}

pub trait Split<E> {
    type Item;

    fn first(&self) -> Option<&Self>;

    fn split(
        &self,
        weigh: fn(&Self) -> u8,
        visitor: &dyn Visitor<Self>,
    ) -> Result<(Self, Self::Item), E>;
}

pub fn any_split<E: 'static, I: 'static, T: Split<E, Item = I> + 'static>(
    whole: &T,
) -> &dyn Split<E, Item = I> {
    whole
}

// A clause relates two values of the hidden type.

pub trait Twin {
    ghost value: { Self → ℕ };

    fn twin(&self) -> Self
        ensures { value result ≡ value self.now };
}

impl Twin for u8 {
    ghost value = { λ it. it };

    fn twin(&self) -> u8 {
        *self
    }
}

pub fn take_twin(twin: &dyn Twin) {}

pub fn give_twin(byte: &u8) {
    take_twin(byte)
}

// A call of a `final` method opens the `dyn` too.

pub trait Sink {
    fn put(&mut self, byte: u8);

    fn last(&self) -> u8;

    final fn put_twice(&mut self, byte: u8) {
        self.put(byte);
        self.put(byte);
    }

    final fn by_ref(&mut self) -> &mut Self {
        self
    }
}

pub trait Clear: Sink {
    fn clear(&mut self);
}

pub struct Latest<'a>(&'a mut u8);

impl Sink for Latest<'_> {
    fn put(&mut self, byte: u8) {
        *self.0 = byte;
    }

    fn last(&self) -> u8 {
        *self.0
    }
}

pub fn fill(sink: &mut dyn Sink) -> u8 {
    sink.put_twice(1);
    sink.by_ref().put(2);
    sink.last()
}

pub fn fill_latest(latest: &mut Latest<'_>) -> u8 {
    fill(latest)
}

pub fn refill(mut boxed: Box<dyn Clear + Drop>) {
    boxed.clear();
    boxed.put_twice(3);
}

pub trait Combined {
    fn decide(&self) -> u8;

    fn beside<T>(self, other: T) -> (Self, T) {
        (self, other)
    }

    fn is_like(&self, other: &Self) -> bool;
}

impl Combined for u8 {
    fn decide(&self) -> u8 {
        *self
    }

    fn is_like(&self, other: &u8) -> bool {
        *self == *other
    }
}

// The `dyn` promises nothing of `beside`.
pub fn with_a_generic_method(number: &u8) -> u8 {
    let it: &dyn Combined = number;
    it.decide()
}
