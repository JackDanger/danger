// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's lifetime, and a method's early and late ones.

#[derive(Clone, Copy)]
pub struct A;

pub trait P<'t> {
    fn get(&self, a: &'t u8) -> &'t u8;

    fn first<'m>(&'m self, a: &'t u8, b: &'m u8) -> &'t u8 {
        self.get(a)
    }

    fn early<'m, 'n: 'm>(&self, a: &'n u8, _b: &'m u8) -> &'m u8 {
        a
    }
}

impl<'x> P<'x> for A {
    fn get(&self, a: &'x u8) -> &'x u8 {
        a
    }
}

impl P<'static> for u8 {
    fn get(&self, a: &'static u8) -> &'static u8 {
        a
    }
}

pub fn any<'t, T: P<'t>>(t: &T, a: &'t u8) -> u8 {
    *t.first(a, &1) & *t.early(a, a)
}

pub fn run() -> u8 {
    let x = 3;
    any(&A, &x) & *A.first(&x, &x)
}
