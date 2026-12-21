// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `for<'a>` bound on a trait whose generic method has a bound that names `'a`.

pub trait Feed<'a> {
    fn pull(&mut self) -> &'a u8;
}

pub trait Unpack<'a> {
    fn unpack<F: Feed<'a>>(feed: &mut F) -> Self;
}

pub trait Owned: for<'a> Unpack<'a> {}

impl<T: for<'a> Unpack<'a>> Owned for T {}

#[derive(Drop)]
pub struct Input<'a>(&'a u8);

impl<'a> Feed<'a> for Input<'a> {
    fn pull(&mut self) -> &'a u8 {
        self.0
    }
}

impl<'a> Unpack<'a> for u8 {
    fn unpack<F: Feed<'a>>(feed: &mut F) -> u8 {
        *feed.pull()
    }
}

impl<'a, T: Unpack<'a>> Unpack<'a> for Option<T> {
    fn unpack<F: Feed<'a>>(feed: &mut F) -> Option<T> {
        Some(T::unpack(feed))
    }
}

pub fn from_borrowed<'a, T: Unpack<'a>>(byte: &'a u8) -> T {
    T::unpack(&mut Input(byte))
}

pub fn from_local<T: for<'a> Unpack<'a>>(byte: u8) -> T {
    T::unpack(&mut Input(&byte))
}

pub fn at_one_lifetime<T: for<'a> Unpack<'a>>(byte: u8) -> T {
    from_borrowed(&byte)
}

pub fn by_supertrait<T: Owned>(byte: u8) -> T {
    from_local(byte)
}

pub fn wrapped<T: Owned>(byte: u8) -> Option<T> {
    by_supertrait(byte)
}

pub fn plain() -> u8 {
    from_local(1)
}

pub fn nested() -> Option<Option<u8>> {
    wrapped(1)
}

/// The associated type takes a bound's lifetimes in the order of its own `for<..>`.
pub mod reordered {
    pub trait Join<'a, 'b> {
        type Joined: Drop;

        fn join(left: &'a u8, right: &'b u8) -> Self::Joined;
    }

    fn in_order<T: for<'a, 'b> Join<'a, 'b>>(left: u8, right: u8) {
        T::join(&left, &right);
    }

    fn at_one<T: for<'a> Join<'a, 'a>>(both: u8) {
        T::join(&both, &both);
    }

    pub fn swapped<T: for<'b, 'a> Join<'a, 'b>>() {
        in_order::<T>(1, 2)
    }

    pub fn merged<T: for<'a, 'b> Join<'a, 'b>>() {
        at_one::<T>(1)
    }
}
