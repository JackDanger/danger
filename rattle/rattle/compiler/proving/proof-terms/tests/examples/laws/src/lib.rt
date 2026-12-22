// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Impls whose laws are goals, and code that relies on them.

use core::marker::{Model, Owns, PhantomData};

pub struct Token<A, B> {
    _types: PhantomData<(A, B)>,
}

unsafe impl<A, B> Owns for Token<A, B> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost agrees = { true };
    ghost definition = { specs.owns_nothing };
}

unsafe impl<A: Sync, B: Sync> Sync for Token<A, B> {}

fn share<T: Sync>(_it: &T) {}

pub fn share_token<B: Sync>(token: &Token<u8, B>) {
    share(token)
}

/// It recurs through a type of its own crate.
pub struct Ring {
    pub next: Token<u8, Ring>,
}

impl Model for Ring {
    ghost Value = { ℕ };
    ghost Ring = { λ _. 0 };
    ghost any = { 0 };
}

pub fn next(ring: &Ring) -> &Token<u8, Ring> {
    &ring.next
}

/// A `&` to it shares its field, so its goal needs to know that a `u8` is `Sync`.
pub struct Byte(u8);

unsafe impl Owns for Byte {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.as_its_field Self-mir specs.byte };
}

unsafe impl Sync for Byte {}

pub trait Shareable: Sync {}

/// Its goal may assume that `T` is `Sync`, by a supertrait.
pub struct Pointing<T>(PhantomData<T>);

unsafe impl<T> Owns for Pointing<T> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.same_as T-name };
}

unsafe impl<T: Shareable> Sync for Pointing<T> {}

#[derive(Copy)]
pub struct Wrapper<T>(T);

/// A derive would borrow the field, which takes a proof by hand.
impl<T: Copy> Clone for Wrapper<T> {
    fn clone(&self) -> Self {
        *self
    }
}

unsafe impl<T> Owns for Wrapper<T> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.wrapping Self-mir T-name };
}

/// `../markers` copies this by `Wrapper`'s law.
#[derive(Copy)]
pub struct Wrapped<T> {
    any: Wrapper<T>,
    nested: Option<Wrapper<Wrapper<(u8, T)>>>,
}

impl<T: Copy> Clone for Wrapped<T> {
    fn clone(&self) -> Self {
        *self
    }
}

fn twice<T: Copy>(it: &Option<Wrapper<(T, u8)>>) -> [Option<Wrapper<(T, u8)>>; 2] {
    [*it, *it]
}

fn table_of<T, D>(it: &(T, core::object::Table<T, D>)) -> core::object::Table<T, D> {
    it.1
}
