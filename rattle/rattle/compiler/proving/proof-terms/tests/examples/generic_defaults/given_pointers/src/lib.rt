// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generic method is given a pointer at its traits' default members.

use core::ops::{Deref, DerefMove, DerefUnsized, DerefUnsizedMut};

pub struct Same(u8);

impl Deref for Same {
    type Target = u8;

    ghost deref_gives = { λ it target. target ≡ it.field-0 };

    fn deref(&self) -> &u8 {
        &self.0
    }
}

pub trait Reads {
    fn read<P: Deref<Target = u8>>(&self, from: &P) -> u8;

    /// Its bound's clause is about a supertrait's member.
    fn take<P: DerefMove<Target = u8>>(&self, from: P) -> u8;
}

pub trait Lends {
    fn shared<'a, P: DerefUnsized<'a>>(&self, from: &'a P);

    fn unique<'a, P: DerefUnsizedMut<'a>>(&self, from: &'a mut P);
}

pub fn both<R: Reads>(reader: &R) -> u8 {
    reader.read(&Same(3)) ^ reader.take(Box::new(4))
}
