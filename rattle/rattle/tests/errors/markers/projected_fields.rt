// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A field's marker may go by an associated type, whose value an impl gives.

trait Array {
    type Item;
}

impl<T, const N: usize> Array for [T; N] {
    type Item = T;
}

struct Inferred<A: Array>(A::Item);
struct Written<A: Array>(*const A::Item);

unsafe impl<A: Array> Send for Written<A> where A::Item: Send {}

struct First<T, const N: usize>(Inferred<[T; N]>);
struct Second<T>(Option<Written<[T; 4]>>);

fn send<T: Send>() {}

fn by_an_inferred_rule() {
    send::<First<*const u8, 4>>()
}

fn by_a_written_impl() {
    send::<Second<*const u8>>()
}

struct Passed<A: Array>(Inferred<A>);
struct PassedTwice<A: Array>(Passed<A>, Written<A>);

fn by_a_parameter<A: Array>() {
    send::<PassedTwice<A>>()
}

struct Bound<A: Array<Item = *const u8>>(Passed<A>);

fn by_a_binding<A: Array<Item = *const u8>>() {
    send::<Bound<A>>()
}

// Only the impl leads from the first of these to the last, whose rule is found later.
struct Early(Passed<Source>);
struct Source;
struct Late(*const u8);

impl Array for Source {
    type Item = Option<Late>;
}

fn by_a_later_type() {
    send::<Early>()
}

trait Sorted: Array {}
struct Inherited<A: Sorted>(Inferred<A>);

fn by_a_supertrait<A: Sorted>() {
    send::<Inherited<A>>()
}

// These are fine.

fn of_a_supertrait<A: Sorted<Item = u8>>() {
    send::<Inherited<A>>()
}

struct ForAll<'a, A>(Inferred<&'a A>) where for<'b> &'b A: Array;

fn of_numbers() {
    send::<First<u64, 4>>();
    send::<Second<u64>>()
}
