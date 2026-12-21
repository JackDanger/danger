// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A derived impl is for every lifetime of its type, so its supertraits have to be too.

use core::cell::Cell;
use core::cmp::Ordering;

#[derive(Clone, Copy, Eq)]
struct Same<'a, 'k>(&'a u8, Keep<'k>);

impl<'k> PartialEq for Same<'static, 'k> {
    fn eq(&self, _other: &Self) -> bool {
        self.1.0.set(self.0);
        true
    }
}

#[derive(Clone, Copy, PartialOrd)]
struct Less<'a, 'k>(&'a u8, Keep<'k>);

impl<'k> PartialEq for Less<'static, 'k> {
    fn eq(&self, _other: &Self) -> bool {
        self.1.0.set(self.0);
        true
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Ord)]
struct Ordered<'a, 'k>(&'a u8, Keep<'k>);

impl<'k> PartialOrd for Ordered<'static, 'k> {
    fn partial_cmp(&self, _other: &Self) -> Option<Ordering> {
        self.1.0.set(self.0);
        None
    }
}

#[derive(Clone, Copy, Eq)]
struct Lasting<T>(T);

impl<T: 'static> PartialEq for Lasting<T> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

// These are fine.

#[derive(Clone, Copy)]
struct Keep<'k>(&'k Cell<&'static u8>);

impl PartialEq for Keep<'_> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Eq for Keep<'_> {}

impl PartialOrd for Keep<'_> {
    fn partial_cmp(&self, _other: &Self) -> Option<Ordering> {
        None
    }
}

impl Ord for Keep<'_> {
    fn cmp(&self, _other: &Self) -> Ordering {
        Ordering::Equal
    }
}

#[derive(Clone, Copy, Eq)]
struct Implied<'a, 'b, T>(&'a &'b T);

impl<'a, 'b: 'a, T: 'b> PartialEq for Implied<'a, 'b, T> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}
