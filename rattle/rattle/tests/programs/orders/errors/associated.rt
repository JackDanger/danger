// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each of these would read an integer as a box, by taking a type from one impl and code from another.

use core::ops::{Deref, DerefMut, Index, IndexMut};

pub trait Number {
    fn number(&self) -> &usize;
    fn number_mut(&mut self) -> &mut usize;
}

pub trait Base {
    type Out;

    fn get(&self) -> &Self::Out;
}

pub trait Sub: Base {
    fn get_mut(&mut self) -> &mut Self::Out;
}

impl<T: Number> Base for T {
    type Out = usize;

    fn get(&self) -> &usize {
        self.number()
    }
}

impl<T: Number> Sub for T {
    fn get_mut(&mut self) -> &mut usize {
        self.number_mut()
    }
}

#[derive(Drop)]
pub struct Both(usize, Box<u8>);

impl Number for Both {
    fn number(&self) -> &usize {
        &self.0
    }

    fn number_mut(&mut self) -> &mut usize {
        &mut self.0
    }
}

pub impl Base for Both as Boxed {
    type Out = Box<u8>;

    fn get(&self) -> &Box<u8> {
        &self.1
    }
}

/// A caller may meet `Base` by `Boxed`, but `Sub` still rests on the default.
fn through_a_bound<T: Number + Base>(value: &mut T) -> &mut T::Out {
    value.get_mut()
}

pub struct Pointer<T>(T);

impl<T: Base> Deref for Pointer<T> {
    type Target = T::Out;

    fn deref(&self) -> &T::Out {
        self.0.get()
    }
}

impl<T: Sub> DerefMut for Pointer<T> {
    fn deref_mut(&mut self) -> &mut T::Out {
        self.0.get_mut()
    }
}

impl<T: Base> Index<bool> for Pointer<T> {
    type Output = T::Out;

    fn index(&self, _index: bool) -> &T::Out {
        self.0.get()
    }
}

impl<T: Sub> IndexMut<bool> for Pointer<T> {
    fn index_mut(&mut self, _index: bool) -> &mut T::Out {
        self.0.get_mut()
    }
}

pub trait Make {
    type Out;

    fn make(&self) -> Self::Out;
}

pub trait Maker: Make {}

impl Make for u8 {
    type Out = Box<u8>;

    fn make(&self) -> Box<u8> {
        Box::new(*self)
    }
}

impl Maker for u8 {}

pub impl Make for u8 as Unboxed {
    type Out = usize;

    fn make(&self) -> usize {
        8
    }
}

mod imported {
    use super::{Both, Boxed, Maker, Pointer, Unboxed};

    fn through_a_result(number: u8) -> impl Maker<Out = Box<u8>> + Drop {
        number
    }

    fn through_deref_mut(pointer: &mut Pointer<Both>) -> &mut Box<u8> {
        &mut **pointer
    }

    fn through_index_mut(pointer: &mut Pointer<Both>) -> &mut Box<u8> {
        &mut (*pointer)[true]
    }
}
