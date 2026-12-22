// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Upcasts.

// Limit: An upcast to an `Fn` trait, or to a trait of the program's own that has ghost members.
// Error: mark both `dyn`s `Unconditional`
pub mod to_closure {
    pub fn case(it: &(dyn Fn() + Drop)) -> &dyn Fn() {
        it
    }
}

// Limit: An upcast to an `Fn` trait, or to a trait of the program's own that has ghost members.
// Error: an upcast to a trait with ghost members
pub mod to_members {
    pub trait Limited {
        ghost limit: { ℕ } = { 0 };

        fn get(&self);
    }

    pub trait Shape: Limited {}

    pub fn case(shape: &dyn Shape) -> &dyn Limited {
        shape
    }
}

// Limit: An upcast to a `dyn` that can be opened from one that can't, as from `DoubleEndedIterator` to `Iterator`.
// Error: that can be opened, from one that can't
pub mod to_opened {
    pub fn case(all: &mut dyn DoubleEndedIterator<Item = u8>) -> &mut dyn Iterator<Item = u8> {
        all
    }
}

// Limit: Keeping a fact about a `dyn`'s value, such as `CallsEnd`, across an upcast.
// Error: has goals that its tactic doesn't prove
pub mod keeps_fact {
    pub trait Named {
        fn name(&self);
    }

    pub trait Shape: Named {}

    #[total]
    pub fn case(shape: &dyn Shape)
        requires { CallsEnd this-call shape.now }
    {
        let named: &dyn Named = shape;
        named.name()
    }
}

// Limit: An upcast that sheds `Clone`, if the new `dyn` can be opened.
// Error: a hidden type that is `Clone`
pub mod sheds_clone {
    pub trait Named {
        fn name(&self);

        final fn touch(&self) {}
    }

    pub fn case(it: &(dyn Named + Clone)) -> &dyn Named {
        it
    }
}

// Limit: An upcast to a `dyn` that has `FnOnce` and lacks `Drop`.
// Error: whose only trait takes `self` by value
pub mod sheds_drop {
    pub fn case(job: Box<dyn FnOnce() + Drop + Unconditional>) -> Box<dyn FnOnce() + Unconditional> {
        job
    }
}

// Limit: An upcast from one trait to only markers, as to `dyn Sync`.
// Error: to one of only markers
pub mod to_markers {
    pub trait Named {
        fn name(&self);
    }

    pub fn case(it: &(dyn Named + Sync)) -> &dyn Sync {
        it
    }
}

// Limit: An upcast to a `dyn` that leaves an associated type open.
// Error: leaves an associated type open
pub mod to_open_type {
    pub trait Source {
        type Item;

        fn skip(&self);
    }

    pub fn case(it: &(dyn Source + Drop)) -> &dyn Source {
        it
    }
}

// Limit: An upcast to a trait that has only `final` methods.
// Error: that has only final methods
pub mod to_final {
    pub trait Named {
        final fn name(&self) {}
    }

    pub fn case(it: &(dyn Named + Drop)) -> &dyn Named {
        it
    }
}

// Limit: An upcast to a trait with a clause that reads `self`.
// Error: with a clause that reads `self`
pub mod clause_reads_self {
    pub trait Still {
        fn rest(&mut self)
            ensures { self.new ≡ self.old };
    }

    pub trait Shape: Still {}

    pub fn case(shape: &dyn Shape) -> &dyn Still {
        shape
    }
}
