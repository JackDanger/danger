// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each of these would confuse an integer and a box, if a second search stood in for the impl that was chosen.

use core::ops::{Deref, DerefSlice, Fn, FnOnce, Index};

pub trait Make {
    type Out;

    fn make() -> Self::Out;
}

impl Make for u8 {
    type Out = Box<u8>;

    fn make() -> Box<u8> {
        Box::new(7)
    }
}

pub impl Make for u8 as Unboxed {
    type Out = usize;

    fn make() -> usize {
        8
    }
}

pub trait Remake: Make {
    fn remake(&self) -> Self::Out;
}

mod unboxed {
    use super::{Remake, Unboxed};

    pub impl Remake for u8 as OnUnboxed {
        fn remake(&self) -> usize {
            8
        }
    }
}

mod returned {
    use super::unboxed::OnUnboxed;
    use super::{Make, Remake};

    fn through_two_bounds() -> impl Make<Out = Box<u8>> + Remake + Drop {
        0u8
    }
}

// ---- The type of a result may infer a name that no search finds.

pub struct Made<T: Make>(T::Out);

#[derive(Drop)]
pub struct Source<T>(Option<T>);

impl<T: Make> Deref for Source<T> {
    type Target = Made<T>;

    fn deref(&self) -> &Made<T> {
        unsafe { &*Box::into_raw_linear(Box::new(Made(T::make()))) }
    }
}

impl<T: Make> Index<bool> for Source<T> {
    type Output = Made<T>;

    fn index(&self, _index: bool) -> &Made<T> {
        unsafe { &*Box::into_raw_linear(Box::new(Made(T::make()))) }
    }
}

impl<T: Make> Fn<()> for Source<T> {
    type Output = Made<T>;

    fn call(&self, _arguments: ()) -> Made<T> {
        Made(T::make())
    }
}

#[derive(Drop)]
pub struct Sources<T>(Option<T>);

impl<T: Make> DerefSlice for Sources<T> {
    type Elem = Made<T>;

    fn deref(&self) -> &[Made<T>] {
        let array: &[Made<T>; 1] = unsafe { &*Box::into_raw_linear(Box::new([Made(T::make())])) };
        array
    }
}

fn through_deref() -> usize {
    let source = Source(None);
    let made: &Made<Unboxed> = &*source;
    made.0
}

fn through_index() -> usize {
    let source = Source(None);
    let made: &Made<Unboxed> = &source[true];
    made.0
}

fn through_a_call() -> Made<Unboxed> {
    let source = Source(None);
    source()
}

fn through_a_slice() -> usize {
    let sources = Sources(None);
    let made: &[Made<Unboxed>] = &sources;
    made[0].0
}

// ---- This needs no name. Generic code gets `FnOnce` from `Fn`, so the type can't have an impl of its own.

#[derive(Drop)]
pub struct Callable;

impl Fn<()> for Callable {
    type Output = usize;

    fn call(&self, _arguments: ()) -> usize {
        8
    }
}

impl FnOnce<()> for Callable {
    type Output = Box<u8>;

    fn call_once(self, _arguments: ()) -> Box<u8> {
        Box::new(7)
    }
}

pub trait Caller {
    type Callee: FnOnce<()>;

    fn run(callee: Self::Callee) -> <Self::Callee as FnOnce<()>>::Output {
        callee.call_once(())
    }
}

impl<F: Fn() -> usize + Drop> Caller for Source<F> {
    type Callee = F;
}

fn through_a_fallback() -> Box<u8> {
    <Source<Callable> as Caller>::run(Callable)
}
