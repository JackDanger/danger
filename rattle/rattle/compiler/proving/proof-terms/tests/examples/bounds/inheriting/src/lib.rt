// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Impls that inherit another crate's default bodies.

use provided::{Exact, Weigh};

#[derive(Clone, Copy)]
pub struct Plain;

impl Exact for Plain {
    fn hint(&self) -> usize {
        1
    }
}

#[derive(Clone, Copy)]
pub struct Told;

impl Exact for Told {
    ghost len_gives = { λ _ len. len ≡ 2 };

    fn hint(&self) -> usize {
        1
    }

    fn len(&self) -> usize {
        2
    }
}

impl<T> Weigh<T> for Plain {
    ghost weight = { λ _. 7 };

    fn weigh(&self) -> u8 {
        7
    }
}

pub fn seven() -> u8
    ensures { result ≡ 7 }
{
    Plain.show(&true)
}

pub fn any_len<T: Exact>(it: &T) -> usize {
    it.len()
}

pub fn both() -> (usize, usize) {
    (any_len(&Plain), any_len(&Told))
}

pub trait Reads<'a> {
    fn read(&self, from: &'a u8) -> u8;

    fn fixed(self) -> u8
    where
        Self: Drop + 'static,
    {
        self.read(&1)
    }
}

impl<'a> Reads<'a> for u8 {
    fn read(&self, from: &'a u8) -> u8 {
        *from
    }
}

/// Its type has that lifetime, so the default is called at it.
impl<'a> Reads<'a> for &'a u8 {
    fn read(&self, from: &'a u8) -> u8 {
        *from
    }
}
