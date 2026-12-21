// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Items that can't be stated.

// Limit: A trait whose methods name its own `dyn`, if it has clauses, an associated type or other arguments there.
// Error: a `dyn` in its own trait's signatures
pub mod own_with_clauses {
    pub trait Tree {
        fn child(&self, index: u8) -> &dyn Tree
            requires { index < 2 };
    }
}

// Limit: A trait whose methods name its own `dyn`, if it has clauses, an associated type or other arguments there.
// Error: a `dyn` in its own trait's signatures
pub mod own_with_type {
    pub trait Tree {
        type Item;

        fn child(&self) -> &dyn Tree<Item = u8>;
    }
}

// Limit: A trait whose methods name its own `dyn`, if it has clauses, an associated type or other arguments there.
// Error: a `dyn` in its own trait's signatures
pub mod own_with_arguments {
    pub trait Tree<T> {
        fn child(&self) -> &dyn Tree<u8>;
    }
}

// Limit: A `dyn` that leaves a supertrait's associated type open.
// Error: a `dyn` that leaves an associated type
pub mod supertrait_type {
    pub trait Source {
        type Item;
    }

    pub trait Named: Source {}

    pub fn case(_: &dyn Named) {}
}

// Limit: A `dyn Sink<S>` whose methods name an associated type of `S`.
// Error: a `dyn` that leaves an associated type
pub mod parameter_type {
    pub trait Source {
        type Item;
    }

    pub trait Sink<S: Source> {
        fn put(&self, it: &S::Item);
    }

    pub fn case<S: Source>(_: &dyn Sink<S>) {}
}

// Limit: A `dyn` whose trait has a supertrait or a bound with a ghost member that has no default.
// Error: a `dyn` that leaves an associated type
pub mod supertrait_member {
    pub trait Limited {
        ghost limit: { ℕ };
    }

    pub trait Named: Limited {}

    pub fn case(_: &dyn Named) {}
}

// Limit: A `dyn` of a trait with an associated type that takes types.
// Error: an associated type that takes types
pub mod takes_types {
    pub trait Wrap {
        type Of<T>;
    }

    pub fn case(_: &dyn Wrap) {}
}

// Limit: Deriving a trait other than `Drop` for a `struct S<F: Family>`, if `Family` has a bound on a `type Of<X>`.
// Error: deriving this trait yet under a bound
pub mod derived_beside_family {
    pub trait Family {
        type Of<X>: Drop;
    }

    #[derive(PartialEq)]
    pub struct Holder<F: Family>(F);
}
