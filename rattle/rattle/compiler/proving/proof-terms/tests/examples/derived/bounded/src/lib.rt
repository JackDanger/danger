// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `drop` assumes a bound's methods only if it may use that type, so other lifetimes may have ended.

use std::hash::Hash;

#[derive(Drop)]
#[keyed_by(Ord)]
pub struct Sorted<T: Ord>(Vec<T>);

/// `Hash` has a generic method.
#[derive(Drop)]
pub struct Hashed<T: Eq + Hash>(Vec<T>);

#[derive(Drop)]
pub struct Names<'a>(Sorted<&'a str>, Hashed<&'a str>);

#[derive(Drop)]
pub struct Nested<T: Eq + Hash>(Option<Hashed<T>>);

#[derive(Drop)]
pub struct Deep<'a>(Nested<&'a u8>);

pub fn outlives_its_elements() {
    let _nested;
    let number = 1u8;
    _nested = Nested(Some(Hashed(vec![&number])));
}

pub trait Close: Drop {
    fn close(&self) -> &u8;
}

pub struct Closing<T: Close>(T);

impl<T: Close> Drop for Closing<T> {
    fn drop(&mut self) {
        self.0.close();
    }
}

#[derive(Drop)]
pub struct Both<T: Close, U: Close>(Closing<T>, U);

impl Close for &u8 {
    fn close(&self) -> &u8 {
        self
    }
}

#[derive(Drop)]
pub struct OneInUse<'a, 'b>(Both<&'a u8, &'b u8>);

#[derive(Drop)]
pub struct View<'a, T: Close>(Vec<&'a T>);

#[derive(Drop)]
pub struct Unused<'a>(View<'a, &'a u8>);

pub trait Unit: Copy {}

/// Its impl has two witnesses of `U: Clone`.
#[derive(Clone, Copy)]
pub struct Amount<U: Unit>(U, Option<U>);
