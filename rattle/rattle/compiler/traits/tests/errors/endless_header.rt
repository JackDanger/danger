// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The header's search has two impls to try at each depth.

trait Endless {}

impl<X: Endless> Endless for X {}
impl<X: Endless> Endless for X {}

trait Other {}

trait Lends {
    type Of<'a>: 'a;
}

struct Wrap<X>(X);

impl<X: Endless + Other> Lends for X {
    type Of<'a> = Wrap<X> where X: 'a;
}

fn uses<T: Lends>() {}
