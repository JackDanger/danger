// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Limit: Keeping a bound like `F: Fn(T) + 'a + 'b` for its second lifetime.
// Error: a call that needs a bound between lifetimes
pub mod second_lifetime {
    use core::marker::Unconditional;

    pub fn case<'a, 'b, T, F: Fn(T) + Unconditional + Drop + 'a + 'b>(
        call: F,
    ) -> Box<dyn Fn(T) + Drop + 'b> {
        Box::new(call)
    }
}

// Limit: Passing an impl for a type that isn't `'static`, if a method that a `dyn` can call by `&self` says `where Self: 'static`.
// Error: a call that needs a bound between lifetimes
pub mod static_method {
    pub trait Keep {
        fn keep(&self)
        where
            Self: 'static;
    }

    impl<T> Keep for Option<T> {
        fn keep(&self)
        where
            Self: 'static,
        {}
    }

    fn ignore<T: Keep>(_: &T) {}

    pub fn case(byte: u8) {
        ignore(&Some(&byte))
    }
}

// Limit: Using a `where Self: 'static` method of a bound like `for<'a> &'a T: Trait`, if the method takes `self` by value, has no receiver or has `Self` in its result.
// Error: through a `dyn` or a bound that lacks it
pub mod static_among_all {
    pub trait Keep {
        fn keep(self)
        where
            Self: 'static;
    }

    pub fn case<T: 'static>(it: &'static T)
    where
        for<'a> &'a T: Keep,
    {
        it.keep()
    }
}

// Limit: Inheriting a default that says `where Self: Weigh + 'a` and uses that bound.
// Error: a call of a function that has no plain contract
pub mod lasting_default {
    pub trait Weigh {
        fn weigh(&self) -> u8;
    }

    pub trait Carry<'a> {
        fn carried(&self) -> u8
        where
            Self: Weigh + 'a,
        {
            self.weigh()
        }
    }

    pub struct Empty;

    impl<'a> Carry<'a> for Empty {}
}
