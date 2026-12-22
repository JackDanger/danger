// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! It stands in for std's boxes. The real ones need the heap's MIR, which these tests don't make.

use core::marker::Owns;
use core::object::DynDrop;
use core::ptr::NonNull;

pub mod prelude {
    pub use crate::Box;
}

#[dyn_form(BoxDyn)]
pub struct Box<T>(NonNull<T>);

unsafe impl<T> Owns for Box<T> {
    ghost Value = { T };
    ghost decode = { T-decode };
    ghost agrees = { true };
    ghost is_elastic = { true };
    ghost definition = { specs.anything Self-mir T-name };
}

impl<T: Drop> Drop for Box<T> {
    fn drop(&mut self) {}
}

#[lang = "box_dyn"]
pub struct BoxDyn<D> {
    data: NonNull<u8>,
    table: NonNull<()>,
}

unsafe impl<D> Owns for BoxDyn<D> {
    ghost Value = { D };
    ghost decode = { D-decode };
    ghost definition = { specs.anything Self-mir D-name };
}

impl<D: DynDrop> Drop for BoxDyn<D> {
    fn drop(&mut self) {}
}
