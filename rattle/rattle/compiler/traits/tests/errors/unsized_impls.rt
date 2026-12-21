// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

trait Two { fn first(&self); fn second(&self); fn owned(self) where Self: Sized; }

impl Two for str { fn first(&self) {} }

trait Takes { fn take(&self, number: u8); }

impl Takes for str { fn take(&self, _number: u16) {} }

trait Safe { fn run(&self); }

impl<T> Safe for [T] { unsafe fn run(&self) {} }

trait Valued { const VALUE: u8; }

impl Valued for str { const VALUE: bool = true; }

trait Fits<T> { const LIMIT: u8; fn same(&self, other: Option<&Self>) -> Box<Self>; fn get(&self) -> Option<&T>; fn owned(self) where Self: Sized; }

impl Fits<u8> for [u8] {
    const LIMIT: u8 = 1;
    fn same(&self, _other: Option<&[u8]>) -> Box<[u8]> { self.into() }
    fn get(&self) -> Option<&u8> { self.first() }
}

trait Own { fn pass<U>(&self, value: U) -> u8; }

impl Own for str { fn pass<U>(&self, value: U) -> U { value } }

trait Alike { fn with(&self, other: &Self); }

impl Alike for str { fn with(&self, _other: u8) {} }

trait Typed { type Out; }

impl Typed for str {}

trait Cloned { fn kept(&self); fn copied(self) where Self: Clone; fn pair<A, B>(&self, a: A, b: B) -> (B, A); }

impl Cloned for str { fn kept(&self) {} fn pair<A, B>(&self, a: A, b: B) -> (B, A) { (b, a) } }

impl dyn Cloned { fn extra(&self) {} }
