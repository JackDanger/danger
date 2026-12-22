// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Function pointers.

// Limit: A pointer or `dyn` parameter beside one of its type in a field, a callee's result or an impl's method.
// Error: with the default contract, when a parameter of the same type may have any
pub mod into_field {
    pub struct Hook(fn());

    pub fn case(run: fn()) -> Hook {
        Hook(run)
    }
}

// Limit: A pointer or `dyn` parameter beside one of its type in a field, a callee's result or an impl's method.
// Error: with the default contract, when a parameter of the same type may have any
pub mod dyn_into_field {
    pub struct Hook<'a>(&'a dyn Fn());

    pub fn case<'a>(run: &'a dyn Fn()) -> Hook<'a> {
        Hook(run)
    }
}

// Limit: A pointer or `dyn` parameter beside one of its type in a field, a callee's result or an impl's method.
// Error: with the default contract, when a parameter of the same type may have any
pub mod beside_result {
    fn make() -> fn() {
        || {}
    }

    pub fn case(_run: fn()) {
        make();
    }
}

// Limit: A pointer or `dyn` parameter beside one of its type in a field, a callee's result or an impl's method.
// Error: with the default contract, when a parameter of the same type may have any
pub mod into_method {
    pub trait Take {
        fn take(run: fn());
    }

    impl Take for u8 {
        fn take(_run: fn()) {}
    }

    pub fn case(run: fn()) {
        u8::take(run)
    }
}

// Limit: Making a pointer of the same type as a parameter.
// Error: making a pointer of the same type as one in a parameter
pub mod like_parameter {
    fn nothing() {}

    pub fn case(_run: fn()) -> fn() {
        nothing
    }
}

// Limit: A pointer to a function that needs a bound on `T`, unless `T` outlives `'static` or one of the pointer's free lifetimes.
// Error: a pointer to a function that needs `T` or its bounds to last
pub mod short_bound {
    fn twin<T: Clone>(it: &T) -> T {
        it.clone()
    }

    pub fn case<T: Clone>() -> fn(&T) -> T {
        twin::<T>
    }
}

// Limit: A pointer to a function that needs a bound on `T`, unless `T` outlives `'static` or one of the pointer's free lifetimes.
// Error: a pointer to a function that needs `T` or its bounds to last
pub mod lending_bound {
    pub trait Get {
        fn get(&self) -> &u8;
    }

    fn get<T: Get>(it: &T) -> &u8 {
        it.get()
    }

    pub fn case<T: Get>() -> fn(&T) -> &u8 {
        get::<T>
    }
}

// Limit: A pointer to a function at a lifetime or a type parameter that the pointer's signature lacks.
// Error: a pointer to a function that needs a lifetime to last
pub mod outside_signature {
    fn ignore<T>(_it: *mut T) {}

    pub fn case<'a>() -> fn(*mut &'a u8) {
        ignore
    }
}

// Limit: A pointer to a function with ghost parameters, starred clauses, or clauses about IO or locks.
// Error: a pointer to a function with ghosts
pub mod ghosts {
    fn haunted()
        ghost count: { ℕ }
    {}

    pub fn case() -> fn() {
        haunted
    }
}

// Limit: A pointer to a function with ghost parameters, starred clauses, or clauses about IO or locks.
// Error: a pointer to a function with ghosts
pub mod starred {
    pub fn case() -> fn() -> usize {
        core::mem::size_of::<u8>
    }
}

// Limit: A pointer to a function with ghost parameters, starred clauses, or clauses about IO or locks.
// Error: a pointer to a function with ghosts
pub mod with_io {
    fn quiet()
        ensures io { io.new ≡ io.old }
    {}

    pub fn case() -> fn() {
        quiet
    }
}

// Limit: A pointer to a function with ghost parameters, starred clauses, or clauses about IO or locks.
// Error: a pointer to a function with ghosts
pub mod locking {
    use std::sync::{Leveled, Mutex, MutexGuard};

    pub fn case() -> fn(&Mutex<u8, Leveled>) -> MutexGuard<'_, u8> {
        Mutex::<u8, Leveled>::lock
    }
}

// Limit: A pointer to a generic method of a type parameter.
// Error: a pointer to a bound's method that is generic
pub mod generic_method {
    pub trait Run {
        fn run<U>();
    }

    pub fn case<T: Run + 'static>() -> fn() {
        T::run::<u8>
    }
}

// Limit: A pointer to a function that needs a bound with a lifetime, such as `T: Parse<'a>`.
// Error: a pointer to a function that needs a bound with lifetimes
pub mod bound_with_lifetime {
    pub trait Parse<'a> {
        fn parse();
    }

    pub fn case<'a, T: Parse<'a> + 'static>() -> fn() {
        T::parse
    }
}

// Limit: A pointer to a function that needs one of the pointer's free lifetimes to outlive a reference that each call picks.
// Error: needs a bound between lifetimes which the pointer doesn't have
pub mod implied_bound {
    fn inner<'a, 'b>(outer: &'a &'b u8) -> &'a u8 {
        *outer
    }

    pub fn case<'b>() -> for<'a> fn(&'a &'b u8) -> &'a u8 {
        inner
    }
}

// Limit: A total call of a pointer that is passed as an `Fn`.
// Error: has goals that its tactic doesn't prove
pub mod total_as_closure {
    fn call<F: Fn()>(run: &F)
        requires { F-Fn.pre run.now tt }
        total_if { F-Fn.call-total_if this-call run tt }
    {
        run()
    }

    pub fn case(run: fn())
        requires { run-fn.pre run tt }
        total_if { run-fn-is_total ≡ true }
    {
        call(&run)
    }
}

// Limit: A pointer that a total function makes to itself, or to another total function in its cycle.
// Error: a pointer to a function in the same cycle
pub mod total_cycle {
    #[total]
    pub fn case() {
        let _again: fn() = case;
    }
}
