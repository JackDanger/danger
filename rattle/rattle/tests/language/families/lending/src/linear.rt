// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! In Rattle, a family says when its types can be dropped.

#![dialect(Rattle)]

pub trait Holder<T> {
    fn hold(value: T) -> Self;

    fn release(self) -> T;
}

pub trait Holders {
    type Linear<T>: Holder<T>;
    type Droppable<T: Drop>: Holder<T> + Drop;
}

pub fn pass_through<H: Holders, T>(value: T) -> T {
    H::Linear::<T>::hold(value).release()
}

pub fn discard<H: Holders, T: Drop>(value: T) {
    H::Droppable::<T>::hold(value);
}
