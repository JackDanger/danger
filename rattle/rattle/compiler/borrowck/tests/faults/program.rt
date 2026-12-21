// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

pub trait Lend {
    type Item<'a>
    where
        Self: 'a;

    fn lend<'a>(&'a mut self) -> Self::Item<'a>;
}

pub trait Show {
    fn show(&self) -> u8;
}

pub struct Mark;

impl Clone for Mark {
    fn clone(&self) -> Mark {
        Mark
    }
}

impl Copy for Mark {}

impl Show for &u8 {
    fn show(&self) -> u8 {
        **self
    }
}

pub fn hide<'a>(byte: &'a u8) -> impl Show + 'a {
    byte
}

pub struct Held<'a>(&'a u8);

pub trait Takes<T> {
    fn take(&self);
}

impl<'a> Takes<Held<'a>> for Mark {
    fn take(&self) {}
}

// Families within families

pub struct Byte(u8);

impl Lend for Byte {
    type Item<'a> = &'a u8;

    fn lend<'a>(&'a mut self) -> &'a u8 {
        &self.0
    }
}

pub fn lend_byte(byte: &mut Byte) -> &u8 {
    byte.lend()
}

pub struct In<L>(u8, L);

impl<L: Lend> Lend for In<L> {
    type Item<'a> = (&'a u8, L::Item<'a>) where Self: 'a;

    fn lend<'a>(&'a mut self) -> Self::Item<'a> {
        (&self.0, self.1.lend())
    }
}

type Four<L> = In<In<In<In<L>>>>;

type Sixteen<L> = Four<Four<Four<Four<L>>>>;

type Deep = Sixteen<Sixteen<Sixteen<Byte>>>;

pub fn lend_deep(deep: &mut Deep) -> &u8 {
    let pointer: for<'a> fn(&'a mut Deep) -> <Deep as Lend>::Item<'a> = Deep::lend;
    let (_, rest) = pointer(deep);
    rest.0
}

pub fn shallow(it: &mut In<In<Byte>>) -> &u8 {
    let (_, rest) = it.lend();
    let first = move || rest.0;
    first()
}
