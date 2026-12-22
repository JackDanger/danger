// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Impls whose headers imply that one lifetime outlives another.

#[derive(Clone, Copy, Drop)]
pub struct Text<'t>(&'t u8);

/// Its field implies `'t: 'r`.
#[derive(Drop)]
pub struct Reader<'r, 't>(&'r mut Text<'t>);

impl Reader<'_, '_> {
    fn first(&mut self) -> u8 {
        *self.0.0
    }

    fn peek(&self) -> u8 {
        *self.0.0
    }
}

pub trait Source {
    fn read(&mut self) -> u8;
}

impl Source for Reader<'_, '_> {
    fn read(&mut self) -> u8 {
        self.first()
    }
}

fn read_from<S: Source>(source: &mut S) -> u8 {
    source.read()
}

pub fn directly(byte: u8) -> u8 {
    let mut text = Text(&byte);
    Reader(&mut text).read()
}

pub fn through_a_bound(text: &mut Text<'_>) -> u8 {
    let mut reader = Reader(text);
    read_from(&mut reader)
}

pub fn through_a_dyn(byte: u8) -> u8 {
    let mut text = Text(&byte);
    let mut reader = Reader(&mut text);
    let source: &mut dyn Source = &mut reader;
    source.read()
}

pub fn in_a_closure(text: &mut Text<'_>) -> u8 {
    let mut reader = Reader(text);
    let mut read = || read_from(&mut reader);
    read()
}

pub fn inherent_in_a_closure(text: &mut Text<'_>) -> u8 {
    let mut reader = Reader(text);
    let mut read = || reader.first();
    read()
}

pub trait Visit<T> {
    fn visit(&self, it: T) -> u8;
}

/// Here the trait's argument implies it.
impl<'r, 't> Visit<Reader<'r, 't>> for u8 {
    fn visit(&self, it: Reader<'r, 't>) -> u8 {
        it.peek()
    }
}

pub fn visit(text: &mut Text<'_>) -> u8 {
    0u8.visit(Reader(text))
}

#[derive(Clone, Copy, Drop, PartialEq)]
pub struct Nested<'a, 'b>(&'a &'b u8);

pub fn is_same_as_clone(byte: u8) -> bool {
    let inner = &byte;
    let nested = Some(Nested(&inner));
    nested.clone() == nested
}

pub fn all_cloned(all: &Vec<Nested<'_, '_>>) -> usize {
    all.clone().len()
}

pub fn cloned_by_a_closure<'a, 'b>(it: Option<&Nested<'a, 'b>>) -> Option<Nested<'a, 'b>> {
    it.map(|nested| nested.clone())
}

pub fn with_static<'a>(it: &Nested<'a, 'static>) -> Nested<'a, 'static> {
    it.clone()
}

pub struct Flushing<S: Source + Drop>(S);

impl<S: Source + Drop> Drop for Flushing<S> {
    fn drop(&mut self) {
        self.0.read();
    }
}

/// Its drop calls `Reader`'s method.
#[derive(Drop)]
pub struct Holder<'r, 't>(Flushing<Reader<'r, 't>>);

pub fn dropped_by_a_closure(text: &mut Text<'_>) {
    let holder = Holder(Flushing(Reader(text)));
    let _unused = move || drop(holder);
}

#[derive(Drop)]
pub struct Wrapper<'r, T>(&'r mut T);

impl Source for Wrapper<'_, Text<'_>> {
    fn read(&mut self) -> u8 {
        *self.0.0
    }
}

pub fn wrapped_in_a_closure(wrapper: &mut Wrapper<'_, Text<'_>>) -> u8 {
    let mut read = || wrapper.read();
    read()
}
