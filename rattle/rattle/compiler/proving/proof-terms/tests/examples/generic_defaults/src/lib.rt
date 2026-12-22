// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Default bodies of a trait's generic methods.

pub trait Source {
    type Item;

    fn next(&mut self) -> Option<Self::Item>;

    /// Its bound on `Self` makes it generic.
    fn skip_all(&mut self)
    where
        Self::Item: Drop,
    {
        while let Some(_item) = self.next() {}
    }

    fn each<F: FnMut(Self::Item) + Unconditional + Drop>(&mut self, mut visit: F) {
        while let Some(item) = self.next() {
            visit(item);
        }
    }
}

pub trait Grow {
    fn one(&mut self, item: u8);

    fn all<S: Source<Item = u8>>(&mut self, items: &mut S) {
        while let Some(item) = items.next() {
            self.one(item);
        }
    }

    fn both<S: Source<Item = u8>>(&mut self, first: &mut S, second: &mut S) {
        self.all(first);
        self.all(second)
    }

    fn first<'a, T>(&self, one: &'a T, _other: &T) -> &'a T
        ensures { result.now ≡ one.now }
    {
        one
    }
}

#[derive(Drop)]
pub struct Once(pub Option<u8>);

impl Source for Once {
    type Item = u8;

    fn next(&mut self) -> Option<u8> {
        self.0.take()
    }
}

/// Its parameters are named as the methods' own are.
#[derive(Drop)]
pub struct Through<S, F>(pub S, pub F);

impl<S: Source, F> Source for Through<S, F> {
    type Item = S::Item;

    fn next(&mut self) -> Option<S::Item> {
        self.0.next()
    }

    fn skip_all(&mut self)
    where
        Self::Item: Drop,
    {
        self.0.skip_all()
    }
}

impl Grow for u8 {
    fn one(&mut self, item: u8) {
        *self ^= item;
    }
}

pub fn through_bounds<G: Grow, S: Source<Item = u8>>(into: &mut G, first: &mut S, second: &mut S) {
    into.both(first, second);
    first.each(|_item| ());
    second.skip_all()
}

pub fn at_impls() -> u8 {
    let (mut sum, mut one, mut other) = (0u8, Once(Some(1)), Once(Some(2)));
    sum.all(&mut one);
    one.skip_all();
    through_bounds(&mut sum, &mut one, &mut other);

    let (mut outer, mut last) = (
        Through(Through(one, ()), ()),
        Through(Through(other, ()), ()),
    );
    through_bounds(&mut sum, &mut outer, &mut last);
    sum
}

pub trait Pick {
    ghost picks: { Self → ℕ → Type 0 } = { λ _ _. ⊤ };

    fn code(&self) -> u8;

    /// Its body is proved at that member's default.
    fn pick<T>(&self, _from: &T) -> u8
        ensures { picks self.now result }
    {
        self.code()
    }

    /// Its bound names its own lifetime.
    fn first<'a, I: Iterator<Item = &'a u8>>(&self, items: &mut I) -> u8 {
        match items.next() {
            Some(item) => *item,
            None => 0,
        }
    }
}

impl Pick for u8 {
    fn code(&self) -> u8 {
        *self
    }
}

pub fn picked<P: Pick>(by: &P, all: &[u8]) -> u8 {
    by.pick(&()) ^ by.first(&mut all.iter())
}

/// A `dyn` has only the method that isn't generic.
pub fn as_object(all: &[u8]) -> u8 {
    let object: &dyn Pick = &1u8;
    object.code() ^ picked(&2u8, all)
}

pub trait Parser {
    fn run(&self) -> u8;

    /// Its own bound is its trait, less this method.
    fn both<P: Parser>(&self, other: &P) -> u8 {
        self.run() ^ other.run()
    }

    fn repeated<const N: usize>(&self) -> [u8; N] {
        [self.run(); N]
    }
}

impl Parser for u8 {
    fn run(&self) -> u8 {
        *self
    }
}

pub fn parsed<P: Parser>(parser: &P) -> ([u8; 2], u8) {
    (parser.repeated::<2>(), parser.both(parser))
}

pub fn parsed_byte() -> ([u8; 2], u8) {
    parsed(&1u8)
}

pub struct Mapped<P, F>(P, F);

pub trait Maps {
    type Value;

    fn map<T: core::any::Any, F: Fn(Self::Value) -> T>(self, f: F) -> Mapped<Self, F> {
        Mapped(self, f)
    }
}

pub struct Bytes;

impl Maps for Bytes {
    type Value = u8;
}

pub struct Words;

impl Maps for Words {
    type Value = u32;

    fn map<T: core::any::Any, F: Fn(u32) -> T>(self, f: F) -> Mapped<Words, F> {
        Mapped(self, f)
    }
}

fn map_known<F: Fn(u8) -> u16>(bytes: Bytes, f: F) -> Mapped<Bytes, F> {
    bytes.map(f)
}

fn map_any<M: Maps, T: core::any::Any, F: Fn(M::Value) -> T + Unconditional>(
    it: M,
    f: F,
) -> Mapped<M, F> {
    it.map(f)
}

pub trait Measure {
    fn width<const N: usize>() -> usize
        ensures { result ≡ N }
    {
        N
    }
}

/// Its constant is named as the method's own is.
impl<const N: usize> Measure for [u8; N] {}

pub fn own_width() -> usize
    ensures { result ≡ 7 }
{
    <[u8; 3] as Measure>::width::<7>()
}
