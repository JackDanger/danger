// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An associated type that a `for<'a>` bound leaves open is a function of `'a`.

pub mod beside;

pub mod closures;
pub mod generic_methods;

pub trait Map<T> {
    type Out: Drop;

    fn map(&self, value: T) -> Self::Out;
}

pub fn leaves_open<M: for<'a> Map<&'a u8>>(_: &M) {}

pub fn fixes<M: for<'a> Map<&'a u8, Out = &'a u8>>(map: &M) -> u8 {
    *map.map(&1)
}

pub fn through_a_reference<T>(_: &T)
where
    for<'a> &'a T: IntoIterator,
{}

pub struct Same;

impl<'a> Map<&'a u8> for Same {
    type Out = &'a u8;

    fn map(&self, value: &'a u8) -> &'a u8 {
        value
    }
}

pub fn calls<M: for<'a> Map<&'a u8>>(map: &M) {
    let local = 1u8;
    map.map(&local);
    leaves_open(map)
}

pub trait MapsAny: for<'a> Map<&'a u8> {}

impl MapsAny for Same {}

pub fn by_a_supertrait<M: MapsAny>(map: &M) {
    let local = 1u8;
    map.map(&local);
    leaves_open(map)
}

pub trait Parse<'a> {
    type Out: Drop;

    fn parse(&self, input: &'a u8) -> Self::Out;
}

impl<'a> Parse<'a> for Same {
    type Out = &'a u8;

    fn parse(&self, input: &'a u8) -> &'a u8 {
        input
    }
}

pub fn by_a_traits_lifetime<P: for<'a> Parse<'a>>(parser: &P) {
    let local = 1u8;
    parser.parse(&local);
}

pub fn meets_each(bytes: &[u8; 2]) {
    calls(&Same);
    by_a_supertrait(&Same);
    by_a_traits_lifetime(&Same);
    through_a_reference(bytes);
}

pub fn walks<T>(all: &T)
where
    for<'a> &'a T: IntoIterator,
    for<'a> <&'a T as IntoIterator>::Item: Drop,
    for<'a> <&'a T as IntoIterator>::IntoIter: Drop,
{
    for _ in all {}
}

pub fn walks_an_array(bytes: &[u8; 2]) {
    walks(bytes)
}

pub trait Source {
    type Error;

    fn first(&self) -> u8;
}

pub trait Reads<'a>: Source {}

/// Its `Error` can't depend on `'a`, so that is one type.
pub fn beside_a_supertrait<R: for<'a> Reads<'a>>(reader: &R) -> u8 {
    reader.first()
}

pub trait Put {
    fn put<W: Drop>(&self, other: W);
}

impl<'a> Put for &'a u8 {
    fn put<W: Drop>(&self, _: W) {}
}

pub fn calls_a_generic_method<M: for<'a> Map<&'a u8>>(map: &M)
where
    for<'a> <M as Map<&'a u8>>::Out: Put,
{
    let local = 1u8;
    map.map(&local).put(2u8);
}

pub fn meets_a_generic_method() {
    calls_a_generic_method(&Same)
}

pub fn sums<T>(all: &T) -> u32
where
    for<'a> &'a T: IntoIterator<Item = &'a u32>,
    for<'a> <&'a T as IntoIterator>::IntoIter: Drop,
{
    all.into_iter().map(|it| *it).sum()
}

pub trait Format {
    type Value<'a>: Drop;

    fn parse<'a>(&self, byte: &'a u8) -> Self::Value<'a>;
}

impl Format for u8 {
    type Value<'a> = u64;

    fn parse<'a>(&self, _: &'a u8) -> u64 {
        7
    }
}

/// The bound on `Value` is asked at all lifetimes, though `u64` has none.
pub fn fixes_a_closed_type<K: for<'a> Format<Value<'a> = u64>>(format: &K) -> u64 {
    let local = 1u8;
    format.parse(&local)
}

pub fn passes_one_on<K: for<'a> Format<Value<'a> = u64>>(format: &K) -> u64 {
    fixes_a_closed_type(format)
}

pub fn meets_a_closed_type() -> u64 {
    passes_one_on(&1u8)
}

/// Such a bound holds only for the call, whatever its type outlives.
pub fn fixes_a_lasting_type<T: 'static, K: for<'a> Format<Value<'a> = T>>(format: &K) -> T {
    let local = 1u8;
    format.parse(&local)
}

pub fn lasts_with_an_open_type<M: for<'a> Map<&'a u8> + 'static>(map: &M) {
    let local = 1u8;
    map.map(&local);
}
