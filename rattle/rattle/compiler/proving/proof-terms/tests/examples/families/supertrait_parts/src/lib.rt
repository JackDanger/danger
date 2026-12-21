// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An associated type that takes types, where an impl takes its supertrait from that of its own bound.

pub trait Named {
    fn name(&self) -> u8;
}

pub trait Sized2d: Named {
    fn width(&self) -> u8;
}

pub trait Sized3d: Sized2d {
    fn depth(&self) -> u8;
}

pub struct Framed<T>(pub T);

impl<T: Named> Named for Framed<T> {
    fn name(&self) -> u8 {
        self.0.name()
    }
}

impl<T: Sized2d> Sized2d for Framed<T> {
    fn width(&self) -> u8 {
        self.0.width()
    }
}

impl<T: Sized3d> Sized3d for Framed<T> {
    fn depth(&self) -> u8 {
        self.0.depth()
    }
}

impl<T: Named, U: Named> Named for (T, U) {
    fn name(&self) -> u8 {
        self.0.name() | self.1.name()
    }
}

impl<T: Sized2d, U: Sized2d> Sized2d for (T, U) {
    fn width(&self) -> u8 {
        self.0.width() | self.1.width()
    }
}

pub trait Display {
    type Of<T: Sized2d>: Sized2d;
}

pub struct Once;

/// The supertrait comes from that of the type's argument.
impl Display for Once {
    type Of<T: Sized2d> = Framed<T>;
}

pub struct Twice;

/// So does a bound of the impl's methods.
impl Display for Twice {
    type Of<T: Sized2d> = Framed<Framed<T>>;
}

pub struct Beside<U>(pub U);

/// It comes from the impl's own bound too.
impl<U: Sized2d> Display for Beside<U> {
    type Of<T: Sized2d> = Framed<(T, Framed<U>)>;
}

fn name_of<D: Display, T: Sized2d>(it: &D::Of<T>) -> u8 {
    it.name() | it.width()
}

pub fn once<T: Sized2d>(it: &Framed<T>) -> u8 {
    name_of::<Once, T>(it)
}

pub fn twice<T: Sized2d>(it: &Framed<Framed<T>>) -> u8 {
    name_of::<Twice, T>(it) | name_of::<Once, Framed<T>>(it)
}

pub fn beside<T: Sized2d, U: Sized2d>(it: &Framed<(T, Framed<U>)>) -> u8 {
    name_of::<Beside<U>, T>(it)
}

fn width_of<T: Sized2d>(it: &T) -> u8 {
    it.name() | it.width()
}

/// The type's argument takes its supertrait from the function's bound.
pub fn of_framed<D: Display, T: Sized2d>(
    it: &D::Of<Framed<T>>,
    framed: &Framed<D::Of<Framed<T>>>,
) -> u8 {
    it.name() | width_of(it) | width_of(framed)
}

pub trait Stack {
    type Whole<T: Sized3d>: Sized3d;
    type Front<T: Sized3d>: Sized2d;
}

/// A supertrait's supertrait.
impl Stack for Once {
    type Whole<T: Sized3d> = Framed<T>;
    type Front<T: Sized3d> = Framed<Framed<T>>;
}

fn names<S: Stack, T: Sized3d>(whole: &S::Whole<Framed<T>>, front: &S::Front<T>) -> u8 {
    whole.name() | whole.depth() | front.name()
}

pub fn stacked<T: Sized3d>(it: &Framed<Framed<T>>) -> u8 {
    names::<Once, T>(it, it)
}
