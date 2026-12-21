// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Making a `dyn`.

// Limit: A `dyn` that may outlive a type whose bounds its impl uses.
// Error: passing on a bound that may be kept
pub mod bound_too_short {
    pub trait Takes<T> {
        fn take(&self, it: T);
    }

    impl<T: Drop> Takes<T> for u8 {
        fn take(&self, _: T) {}
    }

    pub fn case<T: Drop>() -> Box<dyn Takes<T> + Drop> {
        Box::new(1u8)
    }
}

// Limit: A `dyn` that outlives a lifetime in its trait's arguments, as `dyn Fn(&'a u8) + 'static` does.
// Error: outlives a lifetime of the impl
pub mod outlives_closure {
    pub fn case<'a>() -> Box<dyn Fn(&'a u8) + Drop + 'static> {
        Box::new(|_: &'a u8| {})
    }
}

// Limit: A `dyn` that outlives a lifetime in its trait's arguments, as `dyn Fn(&'a u8) + 'static` does.
// Error: outlives a lifetime of the impl
pub mod outlives_impl {
    pub trait Takes<'a> {
        fn take(&self, it: &'a u8);
    }

    impl<'a> Takes<'a> for u8 {
        fn take(&self, _: &'a u8) {}
    }

    pub fn case<'a>() -> Box<dyn Takes<'a> + Drop> {
        Box::new(1u8)
    }
}

// Limit: A `dyn` of a type that isn't `'static`, if one method lends from `self` and one returns `Self`.
// Error: a `dyn` that lends from `self`
pub mod lends_and_clones {
    pub trait Named: Clone {
        fn name(&self) -> &u8;
    }

    pub fn case<T: Named>(it: &T) -> &dyn Named {
        it
    }
}

// Limit: A `dyn` with an `async` method, of a type that is generic or isn't `'static`.
// Error: hides a generic associated type with a lifetime
pub mod async_of_generic {
    use core::future::Future;

    pub trait Store {
        fn get(&self) -> impl Future<Output = u8> + Drop;
    }

    pub fn case<T: Store + 'static>(it: &T) -> &dyn Store {
        it
    }
}

// Limit: A `dyn` with an `async` method, of a type that is generic or isn't `'static`.
// Error: a `dyn` that lends from `self`
pub mod async_of_borrowing {
    use core::future::Future;

    pub trait Store {
        fn get(&self) -> impl Future<Output = u8> + Drop;
    }

    impl Store for &u8 {
        async fn get(&self) -> u8 {
            **self
        }
    }

    pub fn case<'a>(it: &'a &'a u8) -> &'a dyn Store {
        it
    }
}

// Limit: A `dyn` of a generic type whose method lends from a `&T`, as `Fn(&T) -> &u8` does.
// Error: needs a bound between lifetimes
pub mod lends_from_argument {
    pub trait Get<T> {
        fn get<'a>(&self, it: &'a T) -> &'a u8;
    }

    pub fn case<T, G: Get<T>>(it: &G) -> &dyn Get<T> {
        it
    }
}

// Limit: A `dyn Visit<T>` whose method takes a type that holds a `&T`, such as an `Option<&T>`.
// Error: needs a bound between lifetimes
pub mod borrow_inside_argument {
    pub trait Visit<T> {
        fn visit(&self, parent: Option<&T>);
    }

    pub fn case<T, V: Visit<T>>(it: &V) -> &dyn Visit<T> {
        it
    }
}

// Limit: A boxed `dyn` of a generic type, if its only trait has a `pin self` method.
// Error: a generic type as a `dyn`
pub mod pinned_receiver {
    pub trait Job {
        fn run(pin self);
    }

    pub fn case<T: Job + 'static>(it: T) -> Box<dyn Job> {
        Box::new(it)
    }
}

// Limit: Making a `dyn` in a total function that one of its methods reaches.
// Error: in the same cycle of total calls
pub mod in_total_cycle {
    pub trait Named {
        fn name(&self);
    }

    impl Named for u8 {
        #[total]
        fn name(&self) {
            let _it: &dyn Named = self;
        }
    }
}

// Limit: Making a `dyn` that has a method with a ghost parameter or several triples.
// Error: a method that is generic or has ghosts
pub mod ghost_method {
    pub trait Sink {
        fn put(&self)
            ghost count: { ℕ };
    }

    pub fn case<T: Sink>(it: &T) -> &dyn Sink {
        it
    }
}

// Limit: Making, opening or dropping a generic struct that holds such a `dyn` at its own parameters.
// Error: at a type parameter, whose method has ghosts
pub mod held_ghost_method {
    pub trait Sink<T> {
        fn put(&self, it: &T)
            ghost count: { ℕ };
    }

    pub struct Holder<'a, T>(&'a dyn Sink<T>);

    pub fn case<'a, T>(it: &'a dyn Sink<T>) -> Holder<'a, T> {
        Holder(it)
    }
}

// Limit: Making a `dyn` whose method takes a type with an invariant about `Self`'s values, as a ghost field about a `VecDeque<Self>` is.
// Error: a type with an invariant about `Self`
pub mod invariant_about_self {
    use std::collections::VecDeque;

    pub struct Queue<T> {
        all: VecDeque<T>,
        ghost same: { all ≡ all },
    }

    pub trait Visit {
        fn visit(&self, queue: &Queue<Self>);
    }

    pub fn case<T: Visit + 'static>(it: &T) -> &dyn Visit {
        it
    }
}

// Limit: Making a `dyn` that has starred clauses, if it has a `for<'a>` or can be opened.
// Error: with starred clauses that is higher-ranked or can be opened
pub mod starred_opened {
    pub trait Job: Clone {
        fn run(&self)
            requires* { specs.ftrue };
    }

    pub fn case<T: Job + 'static>(it: &T) -> &dyn Job {
        it
    }
}

// Limit: A `dyn` whose method returns a struct or an enum as its future.
// Error: returns a struct or an enum as its future
pub mod struct_future {
    use std::future::{Future, ready};

    pub trait Store {
        fn get(&self) -> impl Future<Output = u8> + Drop;
    }

    impl Store for u8 {
        fn get(&self) -> impl Future<Output = u8> + Drop {
            ready(1u8)
        }
    }

    pub fn case(it: &u8) -> &dyn Store {
        it
    }
}

// Limit: Boxing a `dyn` that may outlive a type in its trait's arguments.
// Error: passing on a bound that may be kept
pub mod argument_too_short {
    use core::marker::Unconditional;

    pub fn case<'a, T, F: Fn(&T) -> bool + Unconditional + Drop + 'a>(
        test: F,
    ) -> Box<dyn FnMut(&T) -> bool + 'a> {
        Box::new(test)
    }
}

// Limit: Using a field with a `dyn Future` at a type parameter that can be opened, or any other field of that type.
// Error: a field with a `dyn Future` at a type parameter
pub mod opened_future_in_field {
    use std::future::Future;

    #[derive(Drop)]
    pub struct Again<T>(Box<dyn Future<Output = T> + Clone + Drop>);
}

// Limit: The same, if its method has a clause about such a parameter.
// Error: at a type parameter, whose method has ghosts or clauses
pub mod held_clause {
    pub trait Source<T> {
        fn same(&self, it: T) -> T
            ensures { result ≡ it };
    }

    #[derive(Drop)]
    pub struct Holder<T>(Box<dyn Source<T> + Drop>);
}

// Limit: The same, if its method has a clause about such a parameter.
// Error: at a type parameter, whose method has ghosts or clauses
pub mod clause_in_output {
    use super::held_clause::Source;
    use std::future::Future;
    use std::pin::Pin;

    #[derive(Drop)]
    pub struct Deep<T>(Pin<Box<dyn Future<Output = Box<dyn Source<T> + Drop>> + Drop>>);
}

// Limit: A pointer or `dyn` parameter beside one of its type in a field, a callee's result or an impl's method.
// Error: with the default contract, when a parameter of the same type may have any
// Wrong: it forgets what the pointer requires
pub mod contract_in_output {
    use std::future::Future;
    use std::pin::Pin;

    type Boxed<T> = Pin<Box<dyn Future<Output = T> + Drop>>;

    pub struct Task<T>(Boxed<T>);

    pub struct Plain(Boxed<fn(u8) -> u8>);

    pub fn case(task: Task<fn(u8) -> u8>) -> Plain {
        let Task(future) = task;
        Plain(future)
    }
}
