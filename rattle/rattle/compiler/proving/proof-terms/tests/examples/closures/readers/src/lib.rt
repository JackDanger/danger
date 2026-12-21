// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure assumes what its parameters imply of the lifetimes that each call picks.

#![dialect(Rust)]

pub struct Reader<'a, 'b>(&'a [&'b str]);

impl<'b> Reader<'_, 'b> {
    fn next(&mut self) -> Option<&'b str> {
        let (first, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(*first)
    }
}

fn skip(reader: &mut Reader<'_, '_>) -> bool {
    reader.next().is_some()
}

fn run(mut rule: impl FnMut(&mut Reader<'_, '_>) -> bool) -> bool {
    let word = String::new();
    rule(&mut Reader(&[word.as_str()]))
}

fn run_object(rule: &mut dyn FnMut(&mut Reader<'_, '_>) -> bool) -> bool {
    rule(&mut Reader(&[])) && run(rule)
}

fn twice(rule: impl Fn(&mut Reader<'_, '_>) -> bool) -> impl Fn(&mut Reader<'_, '_>) -> bool {
    move |reader| rule(reader) && rule(reader)
}

fn passed_on(mut rule: impl for<'b, 'a> FnMut(&mut Reader<'a, 'b>) -> bool) -> bool {
    run(&mut rule) && run_object(&mut rule) && run(rule)
}

pub fn by_bounds() -> bool {
    run(|reader| reader.next().is_some()) && passed_on(twice(skip))
}

pub fn boxed_once(reader: &mut Reader<'_, '_>) -> bool {
    let rule: Box<dyn FnOnce(&mut Reader<'_, '_>) -> bool> = Box::new(|it| skip(it));
    rule(reader)
}

pub trait Visit {
    fn visit<F: FnMut(&mut Reader<'_, '_>) -> bool>(&self, rule: F) -> bool;
}

impl Visit for u8 {
    fn visit<F: FnMut(&mut Reader<'_, '_>) -> bool>(&self, rule: F) -> bool {
        run(rule)
    }
}

pub fn by_a_generic_method(
    it: &impl Visit,
    mut rule: impl FnMut(&mut Reader<'_, '_>) -> bool,
) -> bool {
    it.visit(&mut rule) && it.visit(skip)
}

fn read<'b>(
    word: &'b str,
    rule: &dyn Fn(&mut Reader<'_, 'b>) -> Option<&'b str>,
) -> Option<&'b str> {
    rule(&mut Reader(&[word]))
}

/// A call picks only one of the two.
pub fn at_a_fixed_lifetime(word: &str) -> Option<&str> {
    read(word, &|reader| reader.next())
}

fn choose(rule: impl for<'r, 'b> Fn(&'r [&'b str]) -> &'r str) -> usize {
    rule(&[""]).len()
}

pub fn in_a_result() -> usize {
    choose(|words| words[0])
}

fn view<'r, T, U>(it: &'r T, part: impl Fn(&T) -> &U) -> &'r U {
    part(it)
}

fn view_object<'r, T, U>(it: &'r T, part: &dyn Fn(&T) -> &U) -> &'r U {
    part(it)
}

pub fn of_a_type<T, U>(it: &T, part: impl Fn(&T) -> &U) -> &U {
    view(it, &part)
}

/// The `dyn` is the same as the generic one at these types.
pub fn at_a_borrow<'r, 'b>(
    it: &'r (&'b str, u8),
    part: &dyn for<'a> Fn(&'a (&'b str, u8)) -> &'a u8,
) -> &'r u8 {
    view_object(it, part)
}

pub trait Rule<'b> {
    fn apply(&self, reader: &mut Reader<'_, 'b>) -> bool;
}

impl<'b, F: Fn(&mut Reader<'_, 'b>) -> bool> Rule<'b> for F {
    fn apply(&self, reader: &mut Reader<'_, 'b>) -> bool {
        self(reader)
    }
}
