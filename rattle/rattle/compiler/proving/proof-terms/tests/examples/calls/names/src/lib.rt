// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A first `ensures` with no name is `value` to a caller, alone or not.

pub trait Source {
    fn get(&self) -> bool
        ensures { result ≡ true };
}

pub fn alone(flag: bool) -> bool
    ensures { result ≡ flag }
{
    flag
}

pub fn set(place: &mut bool, value: bool) -> bool
    ensures { result ≡ value }
    ensures stored { place.new ≡ value }
{
    *place = value;
    value
}

pub fn both(place: &mut bool, value: bool) -> bool
    ensures value { result ≡ value }
    ensures { place.new ≡ value }
{
    set(place, alone(value))
}

pub fn through_a_bound<S: Source>(source: &S) -> bool
    ensures { result ≡ true }
{
    source.get()
}

pub fn through_a_dyn(source: &dyn Source) -> bool
    ensures { result ≡ true }
{
    source.get()
}
