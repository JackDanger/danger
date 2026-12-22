// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Ghost state in an algebra that you define. It takes no room, and its functions do nothing.
//!
//! `tests/programs/keyed/in_order` uses it to prove what a channel delivers.

use crate::marker::{Owns, PhantomData};
use crate::mem;

/// How two parts make a whole; see `specs/Threads/Algebra/Parts.antt`. It is `unsafe` only so that a type can keep it.
pub unsafe trait Algebra {
    ghost compose: { specs.algebra.Composition };
}

/// One owner's part of some ghost state. The parts that have one `name` always compose.
#[derive_where(Drop)]
pub struct Element<A: Algebra>(PhantomData<*mut A>);

unsafe impl<A: Algebra> Owns for Element<A> {
    ghost Value = { specs.algebra.Owned };
    ghost decode = { λ _. specs.algebra.owned_of };
    ghost definition = { specs.element_definition A-Algebra.compose };
}

unsafe impl<A: Algebra> Send for Element<A> {}

unsafe impl<A: Algebra> Sync for Element<A> {}

impl<A: Algebra> Element<A> {
    /// The whole of some new state.
    #[inline]
    pub fn new() -> Self
        ghost part: { specs.algebra.Model }
        ensures { result.part ≡ part }
    {
        Element(PhantomData)
    }

    /// The new parts have to fit wherever the old one did.
    #[inline]
    pub fn split(self) -> (Self, Self)
        ghost parts: { specs.algebra.Model → specs.algebra.Model × specs.algebra.Model }
        requires laws { specs.algebra.IsAlgebra A-Algebra.compose }
        requires fits { specs.algebra.MaySplit A-Algebra.compose self.part (parts self.part) }
        ensures left { result.0 ≡ record { name = self.name; part = (parts self.part).0 } }
        ensures right { result.1 ≡ record { name = self.name; part = (parts self.part).1 } }
    {
        (self, Element(PhantomData))
    }

    #[inline]
    pub fn join(self, other: Self) -> Self
        requires { self.name ≡ other.name }
        ensures whole {
            result ≡ record { name = self.name; part = specs.algebra.composed A-Algebra.compose self.part other.part }
        }
        ensures valid { specs.algebra.IsValid result.part }
    {
        let Element(_) = other;
        self
    }

    /// Joins the two and splits them again, in place.
    #[inline]
    pub fn exchange(&mut self, other: &mut Self)
        ghost parts: { specs.algebra.Model → specs.algebra.Model × specs.algebra.Model }
        requires names { self.old.name ≡ other.old.name }
        requires laws { specs.algebra.IsAlgebra A-Algebra.compose }
        requires fits {
            let whole = specs.algebra.composed A-Algebra.compose self.old.part other.old.part in
            specs.algebra.IsValid whole → specs.algebra.MaySplit A-Algebra.compose whole (parts whole)
        }
        ensures valid {
            specs.algebra.IsValid (specs.algebra.composed A-Algebra.compose self.old.part other.old.part)
        }
        ensures names { (self.new.name ≡ self.old.name) × (other.new.name ≡ other.old.name) }
        ensures parts {
            let new = parts (specs.algebra.composed A-Algebra.compose self.old.part other.old.part) in
            (self.new.part ≡ new.0) × (other.new.part ≡ new.1)
        }
    {
        let (left, right) = self.take().join(other.take()).split();
        *self = left;
        *other = right;
    }

    #[inline]
    fn take(&mut self) -> Self
        ensures { result ≡ self.old }
    {
        mem::replace(self, Element::new())
    }
}

/// The algebra of a number that has two owners, who always agree on it.
pub struct Halves;

unsafe impl Algebra for Halves {
    ghost compose = { specs.algebra.composing specs.halves.compose };
}

/// Keep one under a lock and the other outside, and the outside knows a fact about the locked value.
pub type Half = Element<Halves>;

impl Element<Halves> {
    /// Both start at 0.
    #[inline]
    pub fn pair() -> (Half, Half)
        ensures names { result.0.name ≡ result.1.name }
        ensures counts { (specs.halves.count result.0 ≡ 0) × (specs.halves.count result.1 ≡ 0) }
    {
        Half::new().split()
    }

    #[inline]
    pub fn update(&mut self, other: &mut Half)
        ghost change: { ℕ → ℕ }
        requires { self.old.name ≡ other.old.name }
        ensures { specs.halves.Updates change self.old other.old self.new other.new }
    {
        self.exchange(other);
    }

    /// Adds 1 to both.
    #[inline]
    pub fn advance(&mut self, other: &mut Half)
        requires { self.old.name ≡ other.old.name }
        ensures { specs.halves.Updates (λ count. count + 1) self.old other.old self.new other.new }
    {
        self.update(other);
    }
}
