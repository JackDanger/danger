// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl's method may be more general than its trait's.

pub trait Named {
    fn name(&self) -> &str;
}

#[derive(Clone, Copy)]
pub struct Anonymous;

impl Named for Anonymous {
    fn name(&self) -> &'static str {
        "anonymous"
    }
}

#[derive(Clone, Copy)]
pub struct Label<'a>(&'a str);

impl<'a> Named for Label<'a> {
    fn name(&self) -> &'a str {
        self.0
    }
}

fn width<N: Named>(named: &N) -> usize {
    named.name().len()
}

fn widths(text: &str) -> (usize, usize, usize) {
    let object: &dyn Named = &Anonymous;
    (width(&Label(text)), Label(text).name().len(), object.name().len())
}

pub trait Pick {
    fn pick<'a>(first: &'a u8, second: &'a u8) -> &'a u8;
}

impl Pick for Anonymous {
    fn pick<'a, 'b>(_: &'a u8, second: &'b u8) -> &'b u8 {
        second
    }
}

fn picked(given: &u8) -> u8 {
    let local = 1;
    *Anonymous::pick(given, &local)
}

fn pick_by<P: Pick>(given: &u8) -> &u8 {
    P::pick(given, given)
}

pub trait Visitor<'a> {
    fn visit(&mut self, word: &'a str);

    fn visit_twice(&mut self, word: &'a str) {
        self.visit(word);
        self.visit(word);
    }
}

/// Each call picks a lifetime where the trait has its own.
impl Visitor<'_> for Anonymous {
    fn visit(&mut self, _: &str) {}
}

fn at_fewer_lifetimes(given: &u8, word: &str) -> u8 {
    let mut visitor = Anonymous;
    let object: &mut dyn Visitor<'_> = &mut visitor;
    object.visit_twice(word);
    *pick_by::<Anonymous>(given)
}
