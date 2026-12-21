// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calling through a `dyn`.

// Limit: Opening a `dyn` that has a lifetime in its arguments.
// Error: opening a `dyn` that has a lifetime
pub mod opens_with_lifetime {
    pub trait Source<T> {
        final fn skip(&self) {}
    }

    pub fn case(source: &dyn Source<&u8>) {
        source.skip()
    }
}

// Limit: Opening a `dyn` whose trait has a supertrait or a bound with an argument or an associated type.
// Error: a `dyn` of this trait
pub mod supertrait_with_type {
    pub trait Source {
        type Item;

        fn skip(&self);
    }

    pub trait Shape: Source + Clone + Drop {}

    pub fn case(shape: &dyn Shape<Item = u8>) {
        shape.clone();
    }
}

// Limit: Opening a `dyn` whose trait has a supertrait or a bound with an argument or an associated type.
// Error: a `dyn` of this trait
pub mod supertrait_with_argument {
    pub trait Takes<T> {}

    pub trait Shape: Takes<u8> + Clone + Drop {}

    pub fn case(shape: &dyn Shape) {
        shape.clone();
    }
}

// Limit: A call of a generic method through a `dyn`.
// Error: a method that its `dyn` doesn't list
pub mod generic_method {
    pub trait Sink {
        fn put<T>(&self, it: &T);
    }

    pub fn case(sink: &dyn Sink) {
        sink.put(&true)
    }
}

// Limit: Using the future of a `dyn`'s `async` method without boxing it.
// Error: without making it a `dyn Future`
pub mod unboxed_future {
    use core::future::Future;

    pub trait Store {
        fn get(&self) -> impl Future<Output = u8> + Drop;
    }

    pub fn case(store: &dyn Store) {
        let _future = store.get();
    }
}

// Limit: A call through a `dyn` while a lock with a level is held.
// Error: has goals that its tactic doesn't prove
pub mod under_lock {
    use std::sync::{Leveled, Mutex};

    pub trait Named {
        fn name(&self);
    }

    pub fn case(mutex: &Mutex<bool, Leveled>, it: &dyn Named)
        requires { CallsEnd this-call it.now }
    {
        let guard = mutex.lock();
        it.name();
        guard.unlock();
    }
}

// Limit: A total call through a `dyn` that uses up its box, or whose caller limits its effects.
// Error: a total call through a `dyn`
pub mod total_box {
    #[total]
    pub fn case(job: Box<dyn FnOnce() + Unconditional>) {
        job()
    }
}

// Limit: A total call through a `dyn` that uses up its box, or whose caller limits its effects.
// Error: a total call through a `dyn`
pub mod total_limited {
    pub trait Named {
        fn name(&self);
    }

    pub fn case(it: &dyn Named)
        total_if { CallsEnd this-call it.now }
        spec { λ run. limited_to (λ _ _. all_but system_calls) this-clauses run }
    {
        it.name()
    }
}

// Limit: Opening a `dyn` in a total function, if it has ghost members or a method with a `spec`.
// Error: in a function that promises to end
pub mod total_opening {
    pub trait Shape: Clone + Drop {
        ghost sides: { ℕ } = { 0 };
    }

    #[total]
    pub fn case(shape: &dyn Shape) {
        shape.clone();
    }
}

// Limit: A call through a `dyn` in a field, if its trait has a ghost member with no default.
// Error: a `dyn` whose ghost members nothing gives
pub mod member_in_field {
    pub trait Limited {
        ghost limit: { ℕ };

        fn get(&self);
    }

    pub struct Holder<'a>(&'a dyn Limited);

    pub fn case(holder: &Holder<'_>) {
        holder.0.get()
    }
}

// Limit: A call through a `dyn` of a method with a ghost parameter.
// Error: a method that is generic or has ghosts
pub mod ghost_call {
    pub trait Sink {
        fn put(&self)
            ghost count: { ℕ };
    }

    pub fn case(sink: &dyn Sink) {
        sink.put()
    }
}

// Limit: A call through a `dyn` with starred clauses, if it has to end or mustn't panic.
// Error: a call with starred clauses through a `dyn`
pub mod total_starred {
    pub trait Job {
        fn run(&self)
            requires* { specs.ftrue };
    }

    #[total]
    pub fn case(job: &dyn Job) {
        job.run()
    }
}

// Limit: Opening a `dyn` whose trait has a const parameter or a generic associated type.
// Error: a `dyn` of this trait
pub mod opens_with_constant {
    pub trait Shape<const N: usize>: Clone + Drop {}

    pub fn case(shape: &dyn Shape<3>) {
        shape.clone();
    }
}

// Limit: Opening a `dyn` whose trait has a const parameter or a generic associated type.
// Error: a `dyn` of this trait
pub mod opens_with_family {
    pub trait Lends: Clone + Drop {
        type Item<'a>;
    }

    pub fn case(it: &dyn for<'a> Lends<Item<'a> = &'a u8>) {
        it.clone();
    }
}

// Limit: Opening a `dyn` that has a method with a ghost parameter or starred clauses.
// Error: opening a `dyn` whose methods have ghosts or starred clauses
pub mod opens_starred {
    pub trait Job: Clone + Drop {
        fn run(&self)
            requires* { specs.ftrue };
    }

    pub fn case(job: &dyn Job) {
        job.clone();
    }
}

// Limit: Using a method whose types depend on the impl that a `dyn` hides.
// Error: depend on the impl that it hides
pub mod calls_with_view {
    pub struct View<T: Shape>(T::Part);

    pub trait Shape {
        type Part;

        fn view(&self) -> &View<Self>;
    }

    pub fn case(shape: &dyn Shape<Part = u8>) {
        shape.view();
    }
}

// Limit: Using a method whose types depend on the impl that a `dyn` hides.
// Error: depend on the impl that it hides
pub mod passes_with_view {
    pub struct View<T: Shape>(T::Part);

    pub trait Shape {
        type Part;

        fn show(&self, view: &View<Self>);

        final fn touch(&self) {}
    }

    pub fn case(shape: &dyn Shape<Part = u8>) {
        shape.touch()
    }
}

// Limit: Using an opened `dyn`'s hidden type as `Copy`.
// Error: a copy of an opened `dyn`'s hidden type
pub mod hidden_copy {
    pub trait Shape: Copy {
        fn twin(&self) -> Self;
    }

    pub fn case(shape: &dyn Shape) {
        let twin = shape.twin();
        let _pair = (twin, twin);
    }
}

// Limit: Passing an opened `dyn`'s hidden type for a `Clone` bound, if its trait has ghost members.
// Error: passing on an opened `dyn`'s `Clone`
pub mod clone_with_members {
    pub trait Shape: Clone + Drop {
        ghost sides: { ℕ } = { 0 };
    }

    fn twin<T: Shape>(it: T) {
        it.clone();
    }

    pub fn case(shape: &dyn Shape) {
        twin(shape.clone())
    }
}

// Limit: Passing on an opened `dyn`'s bound on its associated type, if that has clauses or outlasts the `dyn`.
// Error: its bound with clauses
pub mod bound_with_clauses {
    pub trait Small {
        fn get(&self) -> u8
            ensures { result < 2 };
    }

    pub trait Source {
        type Item: Small;

        final fn read(&self, it: &Self::Item) {
            it.get();
        }
    }

    pub fn case<T: Small>(source: &dyn Source<Item = T>, it: &T) {
        source.read(it)
    }
}

// Limit: Passing on an opened `dyn`'s bound on its associated type, if that has clauses or outlasts the `dyn`.
// Error: needs a bound between lifetimes
pub mod bound_outlasts {
    pub trait Named {
        fn name(&self);
    }

    pub trait Source {
        type Item: Named;

        final fn hide<'a>(&self, it: &'a Self::Item) -> &'a dyn Named {
            it
        }
    }

    pub fn case<'a, T: Named>(source: &dyn Source<Item = T>, it: &'a T) -> &'a dyn Named {
        source.hide(it)
    }
}

// Limit: Proving a statement by hand while a `dyn` is open.
// Error: while a `dyn` is open
pub mod by_hand_while_open {
    pub trait Shape: Clone + Drop {}

    pub fn case(shape: &dyn Shape, mut byte: u8) {
        let _twin = shape.clone();
        let _pointer = &raw mut byte;
    }
}

// Limit: Relating the ghost members of an opened `dyn` to those of a new one of its hidden type.
// Error: has goals that its tactic doesn't prove
pub mod members_of_new_dyn {
    pub trait Shape: Drop + 'static {
        ghost sides: { ℕ } = { 0 };

        fn twin(&self) -> Self;

        fn count(&self) -> u8
            ensures { result ≡ sides };
    }

    pub fn case(shape: &(dyn Shape + 'static)) -> u8
        ensures { result ≡ dyn-Shape.sides }
    {
        let twin = shape.twin();
        let again: &dyn Shape = &twin;
        again.count()
    }
}

// Limit: Opening a `dyn` in code that can't be reached.
// Error: only in dead code
pub mod dead_opening {
    pub trait Shape: Clone + Drop {}

    pub fn case(shape: &dyn Shape) {
        return;
        shape.clone();
    }
}

// Limit: Opening a `dyn` that borrows a local, if a later statement of that branch borrows it again for that `dyn`.
// Error: begins again later in its branch
pub mod borrowed_again {
    pub trait Count {
        fn count(&self);

        final fn twice(&self) {}
    }

    impl Count for &u8 {
        fn count(&self) {}
    }

    pub fn case(again: bool) {
        let mut number = 1u8;
        let mut borrow = &number;
        while again {
            let it: &dyn Count = &borrow;
            it.twice();
            number = 2;
            borrow = &number;
        }
    }
}
