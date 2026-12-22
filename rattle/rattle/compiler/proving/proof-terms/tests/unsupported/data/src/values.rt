// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values of some types.

pub trait Source {
    type Item: Copy;
}

pub struct Holder<T: Source>(T::Item);

impl<T: Source> Copy for Holder<T> {}

impl<T: Source> Clone for Holder<T> {
    fn clone(&self) -> Self {
        *self
    }
}

#[derive(Clone, Copy, Drop)]
pub struct Eight<T>(T, T, T, T, T, T, T, T);

pub type Huge<T> = Eight<Eight<Eight<Eight<Eight<T>>>>>;

// Limit: Changing a lifetime that a type's fields put in a function pointer.
// Error: a lifetime that a type's fields put in a function pointer
pub mod lifetime_in_field {
    pub struct Maker<T>(core::marker::PhantomData<fn() -> T>);

    pub fn case<'a>(maker: Maker<&'static u8>) -> Maker<&'a u8> {
        maker
    }
}

// Limit: Changing a lifetime inside a function pointer, as from `fn(&'a u8)` to `fn(&'static u8)`.
// Error: a lifetime that varies inside a function's type
pub mod varying_lifetime {
    pub fn case<'a>(f: fn(&'a u8)) -> fn(&'static u8) {
        f
    }
}

// Limit: Passing a struct through a pointer or a `dyn`, if the function uses its fields and one has a lifetime only by a bound.
// Error: a type whose field has a lifetime only by a bound
pub mod lifetime_from_bound {
    pub struct Parser<I: Iterator>(Option<I::Item>);

    pub fn case<'a, I: Iterator<Item = &'a u8>>(
        parser: &Parser<I>,
        visit: fn(&Parser<I>),
    ) -> Option<&'a u8> {
        visit(parser);
        parser.0
    }
}

// Limit: Passing a generic struct with a field like `T::Item` as `Copy`, if no variable or slice parameter holds one.
// Error: a field of an associated type, in a value that the function doesn't name
pub mod nested_item {
    use super::{Holder, Source};

    fn is_copy<T: Copy>() {}

    pub fn case<T: Source>() {
        is_copy::<Holder<T>>();
    }
}

// Limit: Copying another crate's generic struct, if a private field holds one with a field like `T::Item`.
// Error: a copy of another crate's struct
pub mod private_item {
    pub fn case<C: below::Curve + Copy>(dot: &below::Dot<C>) -> below::Dot<C> {
        *dot
    }
}

// Limit: Using a field like `T::Item` in a function that opens a `dyn`.
// Error: a field of an associated type, in a value that the function doesn't name
pub mod item_beside_dyn {
    use super::{Holder, Source};

    pub trait Shape: Clone + Drop {}

    pub fn case<T: Source>(holder: &Holder<T>, shape: &dyn Shape) -> T::Item {
        shape.clone();
        holder.0
    }
}

// Limit: A public field of another crate's struct that also has private ones, if it recurs or has a model.
// Error: a field of another crate's struct that has private ones
pub mod recursive_struct {
    pub fn case(chain: &below::Chain) -> u8 {
        chain.shown
    }
}

// Limit: A public field of another crate's struct that also has private ones, if it recurs or has a model.
// Error: a field of another crate's struct that has private ones
pub mod modeled_struct {
    pub fn case(modeled: &below::Modeled) -> u8 {
        modeled.shown
    }
}

// Limit: A constant or a static that holds a `MaybeUninit`.
// Error: hidden type, a cell, a raw pointer or a `dyn` in it
pub mod uninitialized {
    pub const BLANK: core::mem::MaybeUninit<u8> = core::mem::MaybeUninit::uninit();
}

// Limit: An invariant that compares values of a type parameter.
// Error: whose invariant depends on a type parameter's values
pub mod comparing_invariant {
    pub struct Same<T> {
        a: T,
        b: T,
        ghost are_equal: { a ≡ b },
    }

    pub fn case<T>(same: &Same<T>) -> &T {
        &same.a
    }
}

// Limit: A const argument of more than 32 bits in a field, an impl's header, a closure or a static.
// Error: a const argument of more than 32 bits
pub mod large_argument {
    pub struct Residue<const M: u64>(pub u64);

    pub struct Point(pub Residue<5_000_000_000>);

    pub fn case(point: &Point) -> u64 {
        point.0.0
    }
}

// Limit: A const argument of more than 32 bits in a field, an impl's header, a closure or a static.
// Error: a const argument of more than 32 bits
pub mod beside_long_array {
    pub struct Far {
        pub first: [u8; 5_000_000_000],
        pub last: u8,
    }

    pub fn case(far: &Far) -> &u8 {
        &far.last
    }
}

// Limit: A const argument of more than 32 bits in a field, an impl's header, a closure or a static.
// Error: a constant array whose length has more than 32 bits
pub mod long_array {
    pub fn case() -> &'static [()] {
        &[(); 5_000_000_000]
    }
}

// Limit: A constant index of about 100 million into `[x; N]`.
// Error: exceeds antt's step or memory limit
pub mod far_index {
    pub fn case() -> u8
        ensures { result ≡ 1 }
    {
        let all = [1u8; 200_000_000];
        all[150_000_000]
    }
}

// Limit: Ending a `&mut` inside a value with tens of thousands of nested fields.
// Error: a loan in a value that has too many parts
pub mod huge_loan {
    pub fn case(_huge: super::Huge<&mut u8>) {}
}

// Limit: A cast from a number to a raw pointer.
// Error: a cast from a number to a pointer
pub mod from_number {
    pub fn case(address: usize) -> *const u8 {
        address as *const u8
    }
}

// Limit: An `impl Trait` beside a value of its real type, if a bound fixes an associated type in that.
// Error: an `impl Trait` beside a value of its real type
pub mod respelled {
    use super::Source;

    fn hidden<S: Source>(item: S::Item) -> impl Copy {
        Some(item)
    }

    pub fn case<S: Source<Item = u8>>() -> Option<u8> {
        let _first = hidden::<S>(1);
        Some(2)
    }
}
