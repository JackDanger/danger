// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's method assumes the bounds between its own lifetimes that its signature implies.

#[derive(Drop)]
pub struct Token<'a>(&'a u8);

impl Token<'_> {
    fn text(&self) -> &u8 {
        self.0
    }
}

#[derive(Drop)]
pub struct Reader<'r, 't>(&'r mut Token<'t>);

impl Reader<'_, '_> {
    fn peek(&self) -> u8 {
        *self.0.text()
    }
}

pub trait Read {
    fn read<'r>(&self, token: &'r Token<'_>) -> &'r u8;

    fn visit(&self, reader: &mut Reader<'_, '_>) -> u8;

    fn field<'r>(&self, token: &'r Token<'_>) -> &'r u8 {
        token.0
    }

    fn either<'r>(&'r self, token: &'r Token<'_>) -> &'r u8;
}

impl Read for u8 {
    fn read<'r>(&self, token: &'r Token<'_>) -> &'r u8 {
        token.text()
    }

    fn visit(&self, reader: &mut Reader<'_, '_>) -> u8 {
        reader.peek()
    }

    fn either<'r>(&'r self, token: &'r Token<'_>) -> &'r u8 {
        if *self == 0 { token.text() } else { self }
    }
}

impl Read for bool {
    // Its lifetimes are in another order than the trait's.
    fn read<'a, 'r>(&self, token: &'r Token<'a>) -> &'r u8 {
        token.text()
    }

    fn visit(&self, _: &mut Reader<'_, '_>) -> u8 {
        0
    }

    fn either<'r>(&'r self, token: &'r Token<'_>) -> &'r u8 {
        self.read(token)
    }
}

fn by_bound<'r, R: Read>(it: &'r R, token: &'r Token<'_>) -> (&'r u8, &'r u8) {
    let mut local = Token(it.field(token));
    it.visit(&mut Reader(&mut local));
    (it.read(token), it.either(token))
}

fn by_dyn<'r>(it: &dyn Read, token: &'r Token<'_>) -> &'r u8 {
    let mut local = Token(it.either(token));
    it.visit(&mut Reader(&mut local));
    it.read(token)
}

fn hidden() -> impl Read + Drop {
    1u8
}

pub fn each_way(token: &Token<'_>) {
    1u8.read(token);
    true.read(token);
    by_bound(&1u8, token);
    by_bound(&true, token);
    by_bound(&hidden(), token);
    by_dyn(&1u8, token);
}

/// The shorter lifetime may be the trait's.
pub trait Flatten<'a> {
    fn flatten(outer: &'a &u8) -> &'a u8 {
        *outer
    }
}

impl Flatten<'_> for u8 {}

pub trait First<'a> {
    fn first(&self, token: Option<&'a Token<'_>>) -> Option<&'a u8>;
}

impl<'a> First<'a> for u8 {
    fn first(&self, token: Option<&'a Token<'_>>) -> Option<&'a u8> {
        token.map(|it| it.0)
    }
}

fn flatten_a_local<T: for<'a> Flatten<'a>>() -> u8 {
    let local = 1u8;
    *T::flatten(&&local)
}

pub fn flatten_by_a_dyn(token: &Token<'_>) -> bool {
    let object: &dyn for<'a> First<'a> = &flatten_a_local::<u8>();
    object.first(Some(token)).is_some()
}

pub trait Lookup {
    fn get<'a, 'b>(key: &'b u8) -> (Option<&'a &'b u8>, &'a u8);
}

/// It doesn't assume `'b: 'static`.
impl Lookup for u8 {
    fn get<'a, 'b>(_: &'b u8) -> (Option<&'a &'b u8>, &'static u8) {
        (None, &0)
    }
}

pub fn look_up_a_local() -> u8 {
    let key = 1u8;
    *<u8 as Lookup>::get(&key).1
}

pub trait Take {
    fn take<'a, 'b>(from: Self, key: &'b u8) -> (Option<&'a &'b u8>, &'a u8);
}

/// `proofs/Lib.antt` shows that it assumes `'b: 'a`, and not `'b: 'c`.
impl Take for Token<'static> {
    fn take<'a, 'b, 'c>(from: Token<'c>, _: &'b u8) -> (Option<&'a &'b u8>, &'c u8) {
        (None, from.0)
    }
}
