// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A struct is invariant in a bounded type only if some field is one of that bound's types.

trait Source {
    type Item;
}

impl<'a> Source for &'a u8 {
    type Item = fn(&'a u8);
}

struct Holds<S: Source>(S);
struct Projects<S: Source>(S, S::Item);

struct AroundHolds<S: Source>(Holds<S>);
struct AroundProjects<S: Source>(Projects<S>);

fn shortens_an_item<'a>(long: AroundProjects<&'static u8>) -> AroundProjects<&'a u8> {
    long
}

struct NamesHolds<'a>(Holds<&'a u8>);
struct NamesProjects<'a>(Projects<&'a u8>);

fn shortens_a_named_item<'a>(long: NamesProjects<'static>) -> NamesProjects<'a> {
    long
}

// These are fine.

fn shortens_a_named_source<'a>(long: NamesHolds<'static>) -> NamesHolds<'a> {
    long
}

fn shortens_the_source<'a>(long: AroundHolds<&'static u8>) -> AroundHolds<&'a u8> {
    long
}
