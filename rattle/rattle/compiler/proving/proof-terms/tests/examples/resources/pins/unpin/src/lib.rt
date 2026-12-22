// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bound `T: Unpin`, and the types that meet it.

use core::future::Ready;
use core::marker::Unpin;
use core::mem;

pub fn exchange<T: Unpin>(place: &pin mut T, new: T) -> T
    ensures { (result ≡ place.old) × (place.new ≡ new) }
{
    mem::replace(&mut *place, new)
}

pub fn pin_and_exchange<T: Unpin>(place: &mut T, new: T) -> T {
    exchange(&pin mut *place, new)
}

pub struct Wrapper<F, T> {
    pub pin inner: F,
    pub other: T,
}

impl<F: Unpin, T> Unpin for Wrapper<F, T> {}

/// Only the `pin` field has to be `Unpin`.
pub fn wrappers<F: Unpin, T>(
    place: &mut Wrapper<Wrapper<F, T>, T>,
    new: Wrapper<Wrapper<F, T>, T>,
) -> Wrapper<Wrapper<F, T>, T> {
    pin_and_exchange(place, new)
}

pub fn take_inner<T>(wrapper: &pin mut Wrapper<u8, T>) -> u8 {
    mem::replace(&mut wrapper.inner, 0)
}

pub fn built_in<'a>(
    number: &mut u8,
    shared: &mut &'a u8,
    slice: &mut &'a [u8],
    pair: &mut (u8, bool),
    array: &mut [u8; 2],
    option: &mut Option<u8>,
    code: &mut fn(),
) {
    pin_and_exchange(number, 1);
    let (same_shared, same_slice, same_code) = (*shared, *slice, *code);
    pin_and_exchange(shared, same_shared);
    pin_and_exchange(slice, same_slice);
    pin_and_exchange(pair, (1, true));
    pin_and_exchange(array, [1, 2]);
    pin_and_exchange(option, None);
    pin_and_exchange(code, same_code);
}

pub fn unique<'a, T>(place: &mut &'a mut T, new: &'a mut T) -> &'a mut T {
    pin_and_exchange(place, new)
}

/// Its field is private to `core`.
pub fn hidden<T>(place: &mut Ready<T>, new: Ready<T>) -> Ready<T> {
    pin_and_exchange(place, new)
}

/// This crate doesn't know what a `String` owns.
pub fn modeled(place: &mut String, new: String) -> String {
    pin_and_exchange(place, new)
}

pub fn share_array<T: Unpin>(all: &pin mut [T; 2]) -> &[T; 2] {
    &*all
}
