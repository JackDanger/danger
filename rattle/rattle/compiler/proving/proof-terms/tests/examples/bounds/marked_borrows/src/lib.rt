// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A marker's bound on a type with a lifetime.

pub struct Shared<'a, T>(&'a T);

fn twice<T: Copy>(it: T) -> (T, T) {
    (it, it)
}

fn shared<T: Sync>(_: &T) {}

/// The type's impl gives the same at any lifetime.
pub fn copied<'a, T>(it: Option<&'a T>) -> (Option<&'a T>, Option<&'a T>)
where
    Option<&'a T>: Copy,
{
    (it, it)
}

pub fn passed<'a, T>(it: Option<&'a T>) -> (Option<&'a T>, Option<&'a T>)
where
    Option<&'a T>: Copy,
{
    twice(it)
}

/// A call uses the bound at the lifetime that it has.
pub fn at_own<'a, T>(it: &Shared<'a, T>)
where
    Shared<'a, T>: Sync,
{
    shared(it)
}

/// `Sync` doesn't depend on it.
pub fn at_another<'a: 'static, T: 'static>(it: &Shared<'static, T>)
where
    Shared<'a, T>: Sync,
{
    shared(it)
}

pub fn at_static<T: 'static>(it: &Shared<'static, T>)
where
    Shared<'static, T>: Sync,
{
    shared(it)
}
