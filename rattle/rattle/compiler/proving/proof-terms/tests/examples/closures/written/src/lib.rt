// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A written impl of a closure trait may be `Unconditional`.

use core::marker::{Model, Unconditional};

#[derive(Drop)]
pub struct Identity;

impl Fn<(u8,)> for Identity {
    type Output = u8;

    fn call(&self, arguments: (u8,)) -> u8 {
        arguments.0
    }
}

/// Like a `Box`, it is just its closure to a contract.
#[derive(Drop)]
pub struct Clear<F>(pub F);

impl<F> Model for Clear<F> {
    ghost Value = { F };
    ghost Clear = { λ it. it };
}

impl<A, R, F: Fn<A, Output = R>> Fn<A> for Clear<F> {
    type Output = R;

    ghost pre = { F-Fn.pre };

    fn call(&self, arguments: A) -> R {
        F::call(&self.0, arguments)
    }
}

#[derive(Drop)]
pub struct Safe<F>(pub F);

impl<A, R, F: Fn<A, Output = R> + Unconditional> Fn<A> for Safe<F> {
    type Output = R;

    fn call(&self, arguments: A) -> R {
        F::call(&self.0, arguments)
    }
}

pub fn apply<F: FnOnce(u8) -> u8 + Unconditional>(f: F) -> u8 {
    f(1)
}

pub fn by_default() -> u8 {
    apply(Identity);
    apply(&Identity);
    apply(Safe(|x: u8| x))
}

pub fn by_its_closure() -> u8 {
    apply(Clear(Identity));
    apply(Clear(&Clear(|x: u8| x)))
}

pub fn by_a_bound<F: Fn(u8) -> u8 + Unconditional + Drop>(f: F) -> u8 {
    apply(Safe(&f));
    apply(&Clear(&f));
    let clear = Clear(f);
    clear(2);
    apply(clear)
}

pub fn returned<F>(f: F) -> impl Fn(u8) -> u8 + Unconditional + Drop
where
    F: Fn(u8) -> u8 + Unconditional + Drop,
{
    Clear(f)
}
