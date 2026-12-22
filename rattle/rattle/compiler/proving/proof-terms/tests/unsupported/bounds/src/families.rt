// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic associated types.

use crate::Run;

pub trait Family {
    type Of<X>;

    fn wrap<X>(it: X) -> Self::Of<X>;
}

pub trait Lend {
    type Item<'a>;
}

pub trait Runners {
    type Of<X>: Run;
}

fn run<F: Runners>(it: &F::Of<u8>) {
    it.run()
}

// Limit: A closure that returns `F::Of<u8>`, or an impl that gives it as a type, where `F` is a parameter.
// Error: that gives types to a bound's generic associated type
pub mod closure_result {
    use super::Family;

    fn apply<R, W: FnOnce() -> R + Unconditional>(work: W) -> R {
        work()
    }

    pub fn case<F: Family>() -> F::Of<u8> {
        apply(|| F::wrap(0))
    }
}

// Limit: A closure that returns `F::Of<u8>`, or an impl that gives it as a type, where `F` is a parameter.
// Error: that gives types to a bound's generic associated type
pub mod given_type {
    use super::Family;

    pub trait Has {
        type Part;
    }

    pub struct Bytes<F>(F);

    impl<F: Family> Has for Bytes<F> {
        type Part = F::Of<u8>;
    }

    fn apply<H: Has>(_: &H::Part) {}

    pub fn case<F: Family>(it: &F::Of<u8>) {
        apply::<Bytes<F>>(it)
    }
}

// Limit: Keeping its bound past the call, if its trait has several arguments that may end.
// Error: may be kept for longer
pub mod kept_bound {
    use crate::Run;

    pub trait Lend<T> {
        type Item<'a>: Run + Drop;

        fn lend(it: &u8) -> Self::Item<'_>;
    }

    pub fn case<'a, T: 'a, L: Lend<T> + 'a>() -> Box<dyn Fn() + Drop + 'a> {
        Box::new(|| L::lend(&1).run())
    }
}

// Limit: A `dyn` whose hidden type has an `L::Item<'a>` among its arguments, or is one.
// Error: hides a generic associated type with a lifetime
pub mod hidden {
    pub trait Lend {
        type Item<'a>: crate::Run + Drop + 'a;
    }

    pub fn case<'a, L: Lend>(it: L::Item<'a>) -> Box<dyn crate::Run + Drop + 'a> {
        Box::new(it)
    }
}

// Limit: Passing an `L::Item<'a>` through a `dyn` or a function pointer.
// Error: a call through a `dyn` that passes
pub mod through_dyn {
    pub fn case<'a, L: super::Lend>(it: L::Item<'a>, work: &dyn Fn(L::Item<'a>)) {
        work(it)
    }
}

// Limit: Passing an `L::Item<'a>` through a `dyn` or a function pointer.
// Error: a call through a pointer whose signature
pub mod through_pointer {
    pub fn case<'a, L: super::Lend>(it: L::Item<'a>, work: fn(L::Item<'a>)) {
        work(it)
    }
}

// Limit: Passing an impl that wraps a parameter's, as `type Of<X> = Option<F::Of<X>>` does.
// Error: whose generic associated type wraps a bound's
pub mod wrapped {
    pub trait Family {
        type Of<X>;
    }

    impl<F: Family> Family for Option<F> {
        type Of<X> = Option<F::Of<X>>;
    }

    fn apply<F: Family>() {}

    pub fn case<F: Family>() {
        apply::<Option<F>>()
    }
}

// Limit: Passing an impl that wraps a parameter's, as `type Of<X> = Option<F::Of<X>>` does.
// Error: whose generic associated type wraps a bound's
pub mod wrapped_at_a_lifetime {
    use super::Lend;
    use super::wrapped::Family;

    impl<'a, L: Lend> Family for &'a L {
        type Of<X> = (X, L::Item<'a>);
    }

    fn apply<F: Family>() {}

    pub fn case<'a, L: Lend + 'a>() {
        apply::<&'a L>()
    }
}

// Limit: Passing an impl in which its drop uses a borrow of a type that isn't `'static`, if its only bound is `Drop`.
// Error: a bound between lifetimes which the function's trait doesn't have
pub mod borrowed_parameter {
    pub trait Lend {
        type Item<'a>: Drop
        where
            Self: 'a;
    }

    pub struct View<'a, T>(&'a T);

    impl<T> Drop for View<'_, T> {
        fn drop(&mut self) {}
    }

    impl<T> Lend for Option<T> {
        type Item<'a> = View<'a, T>
        where
            Self: 'a;
    }

    fn take<L: Lend>(_: &L) {}

    pub fn case<T>(it: &Option<T>) {
        take(it)
    }
}

// Limit: Giving another trait's generic method a closure that takes an `L::Item<'_>`.
// Error: a bound between lifetimes which the function's trait doesn't have
pub mod closure_of_a_method {
    use crate::Run;

    pub trait Lend {
        type Item<'a>: Run + Drop
        where
            Self: 'a;
    }

    pub trait Each: Lend {
        fn each<F: FnOnce(Self::Item<'_>) + Unconditional>(&self, work: F);
    }

    pub fn case<L: Each>(it: &L) {
        it.each(|item| item.run())
    }
}

// Limit: Meeting a `for<'a>` bound over an `L::Item<'a>` by an impl that needs the bound which that type declares.
// Error: a bound between lifetimes which the function's trait doesn't have
pub mod ranked_by_an_impl {
    use super::closure_of_a_method::Lend;
    use crate::Run;

    pub trait Take<T> {
        fn take(&self, it: T);
    }

    impl<T: Run + Drop> Take<T> for u8 {
        fn take(&self, it: T) {
            it.run()
        }
    }

    fn each<L: Lend, F>(_: &F)
    where
        for<'a> F: Take<L::Item<'a>>,
    {}

    pub fn case<L: Lend>() {
        each::<L, u8>(&0)
    }
}

// Limit: Using its bound at a trait's own lifetime, in that trait's method.
// Error: a bound between lifetimes which the function's trait doesn't have
pub mod at_a_traits_lifetime {
    use super::closure_of_a_method::Lend;

    pub trait At<'a, L: Lend> {
        fn case(_: L::Item<'a>) {}
    }
}

// Limit: Passing a plain function a method's own `where` on it.
// Error: may be kept for longer
pub mod methods_own_bound {
    use crate::Run;

    fn run<L: Lend>(_: &L)
    where
        for<'a> L::Item<'a>: Run,
    {}

    pub trait Lend {
        type Item<'a>;

        fn name(&self) -> &u8;

        fn case(&self)
        where
            for<'a> Self::Item<'a>: Run,
        {
            run(self)
        }
    }
}

// Limit: Passing an impl in which it borrows, if a bound fixes it and its bound's trait returns a borrow of `self`.
// Error: a bound between lifetimes which the function's trait doesn't have
pub mod borrowing {
    pub trait Get {
        fn get(&self) -> &u8;
    }

    impl Get for &u8 {
        fn get(&self) -> &u8 {
            *self
        }
    }

    pub trait Lend {
        type Item<'a>: Get;
    }

    impl Lend for u8 {
        type Item<'a> = &'a u8;
    }

    fn apply<L: for<'a> Lend<Item<'a> = &'a u8>>() {}

    pub fn case() {
        apply::<u8>()
    }
}

// Limit: Passing an impl for `type Of<X>: Peek`, if `Peek` returns a borrow of `self`.
// Error: or has a lifetime
pub mod lending_by_types {
    pub trait Peek {
        fn peek(&self) -> &u8;
    }

    impl<X> Peek for (u8, X) {
        fn peek(&self) -> &u8 {
            &self.0
        }
    }

    pub trait Keys {
        type Of<X>: Peek;
    }

    impl Keys for u8 {
        type Of<X> = (u8, X);
    }

    fn apply<K: Keys>(it: &K::Of<u8>) -> u8 {
        *it.peek()
    }

    pub fn case(it: &(u8, u8)) -> u8 {
        apply::<u8>(it)
    }
}

// Limit: Passing an impl in which a type parameter meets its bound, as in `type Of<X> = T`.
// Error: whose bound comes from the impl's own
pub mod by_parameter {
    use super::{Runners, run};
    use crate::Run;

    impl<T: Run> Runners for Option<T> {
        type Of<X> = T;
    }

    pub fn case<T: Run>(it: &T) {
        run::<Option<T>>(it)
    }
}

// Limit: Passing an impl in which its bound needs a `for<'a>` bound that isn't the function's own.
// Error: whose impl needs a `for<'a>` bound
pub mod for_all {
    use super::{Runners, run};

    pub trait Take<T> {
        fn take(it: T);
    }

    impl<'a> Take<&'a u8> for u8 {
        fn take(_: &'a u8) {}
    }

    impl<T: for<'a> Take<&'a u8>> crate::Run for Option<T> {
        fn run(&self) {
            T::take(&0)
        }
    }

    impl Runners for u8 {
        type Of<X> = Option<u8>;
    }

    pub fn case(it: &Option<u8>) {
        run::<u8>(it)
    }
}

// Limit: In a total function, calling a method of the bound on `F::Of<X>`.
// Error: in a function that has to end
pub mod total_method {
    use crate::Run;

    #[total]
    pub fn case<F: super::Runners>(it: &F::Of<u8>) {
        it.run()
    }
}

// Limit: Calling a method of the bound on one that is given another with a lifetime, as in `F::Of<L::Item<'a>>`.
// Error: giving a generic associated type another that has a lifetime
pub mod nested {
    use super::{Lend, Runners};
    use crate::Run;

    pub fn case<'a, F: Runners, L: Lend>(it: F::Of<L::Item<'a>>) -> F::Of<L::Item<'a>> {
        it.run();
        it
    }
}

// Limit: One that is given both such a type and a lifetime of a `for<'b>`.
// Error: beside a lifetime of a
pub mod nested_under_binder {
    use super::{Family, Lend};

    pub fn case<'a, F: Family, L: Lend>(_: for<'b> fn(F::Of<(&'b u8, L::Item<'a>)>)) {}
}

// Limit: Calling a generic method, such as `hash`, of the bound on `F::Of<X>`.
// Error: this method of a generic associated type's bound
pub mod family_method {
    pub trait Visit {
        fn visit<V>(&self, visitor: &V);
    }

    pub trait Family {
        type Of<X>: Visit;
    }

    pub fn case<F: Family>(it: &F::Of<u8>) {
        it.visit(&1u8)
    }
}

// Limit: Calling a method through a bound, if it has its own `where for<'a> Self::Item<'a>: Run`.
// Error: a method with its own `for<'a>` bound
pub mod own_for_all {
    use crate::Run;

    pub trait Lend {
        type Item<'a>;

        fn run_all(&self)
        where
            for<'a> Self::Item<'a>: Run;
    }

    pub fn case<L: Lend>(it: &L)
    where
        for<'a> L::Item<'a>: Run,
    {
        it.run_all()
    }
}

// Limit: Passing an impl that has such a method.
// Error: an impl whose method has its own `for<'a>` bound
pub mod own_for_all_in_impl {
    use super::own_for_all::Lend;
    use crate::Run;

    pub struct Lent<'a>(pub &'a u8);

    impl Run for Lent<'_> {
        fn run(&self) {}
    }

    impl Lend for u8 {
        type Item<'a> = Lent<'a>;

        fn run_all(&self)
        where
            for<'a> Self::Item<'a>: Run,
        {}
    }

    fn keep<L: Lend>(_: &L) {}

    pub fn case() {
        keep(&1u8)
    }
}

// Limit: A `where` bound on an associated type that takes types, if its trait declares a bound that leads to the same trait.
// Error: may get different impls of it
pub mod two_routes {
    pub trait Key {
        ghost key: { Self → ℕ };
    }

    pub trait Fine: Key {}

    pub trait Family {
        type Of<T>: Fine;
    }

    fn both<T: Key + Fine>(_: &T) {}

    pub fn case<F: Family>(it: &F::Of<u8>)
    where
        F::Of<u8>: Key,
    {
        both(it)
    }
}
