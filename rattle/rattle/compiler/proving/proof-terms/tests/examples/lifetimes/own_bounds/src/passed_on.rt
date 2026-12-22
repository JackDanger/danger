// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generic method's own bound ends with the call, so a callee has other bounds between lifetimes for it.

trait Finds {
    fn find<Q>(&self, wanted: &Q) -> &u8;
}

fn any<T: Finds>(it: &T) -> u8 {
    *it.find(&1u8)
}

trait Searches {
    fn search<T: Finds>(it: &T) -> u8;
}

impl Searches for u8 {
    fn search<T: Finds>(it: &T) -> u8 {
        any(it)
    }
}

struct Through<S>(S);

impl<S: Searches> Searches for Through<S> {
    fn search<T: Finds>(it: &T) -> u8 {
        S::search(it)
    }
}
