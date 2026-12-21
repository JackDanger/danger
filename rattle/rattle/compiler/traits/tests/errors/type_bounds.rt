// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[derive(Clone, Drop)]
struct Sent<T: Send>(T);

fn in_signature(sent: &Sent<*mut u8>) {}

fn in_generic_signature<T>(sent: Option<&Sent<T>>) {}

impl<T> Sent<T> {
    fn gets_no_second_error(&self) {}
}

static IN_STATIC: Option<fn(Sent<*mut u8>)> = None;

struct InField(Sent<*mut u8>);

enum InVariant<T> {
    Some(Option<Sent<T>>),
}

trait Carries<T: Send> {}

fn in_bound<T, C: Carries<T>>() {}

trait InSupertrait: Carries<*mut u8> {}

fn at_known_impl(value: <i8 as Family>::Of<*mut u8>) {}

struct AtKnownImpl<T>(<i8 as Family>::Of<T>);

// These are fine.

impl<T: Send> Sent<T> {
    fn wraps(&self, other: &Sent<Option<T>>) {}
}

type Alias<T> = Sent<T>;

fn through_alias(sent: &Alias<u8>) {}

#[derive(Clone, Drop)]
struct Bounded<T: Send>(Sent<(T, u8)>);

trait Takes<X> {}

trait TakesSent<T: Send>: Takes<Sent<T>> {}

trait Family {
    type Of<T: Send>;
}

impl Family for u8 {
    type Of<T: Send> = Sent<T>;
}

impl Family for i8 {
    type Of<T: Send> = Option<T>;
}

struct MeetsClause<T: Send>(<i8 as Family>::Of<T>);

trait Lends<T: Send>: Carries<T> {
    type Lent<'a>: Carries<T> + Takes<Sent<T>>;
}
