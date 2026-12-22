// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closures whose results need the `'a: 'r` that a parameter `&'r X<'a>` implies.

#![dialect(Rust)]

use std::cell::{Ref, RefCell};

pub struct Token<'a> {
    text: &'a str,
    line: u8,
}

pub trait Named {
    fn name(&self) -> &str;
}

impl Named for Token<'_> {
    fn name(&self) -> &str {
        self.text
    }
}

fn name_of<T: Named>(it: &T) -> &str {
    it.name()
}

fn apply<T>(it: &T, read: impl Fn(&T) -> &str) -> &str {
    read(it)
}

fn apply_mut<T>(it: &mut T, mut read: impl FnMut(&mut T) -> &str) -> &str {
    read(it)
}

fn at_token<'a>(token: &Token<'a>, read: impl for<'r> FnOnce(&'r Token<'a>) -> &'r str) -> usize {
    read(token).len()
}

pub fn shortened<'r>(token: &'r Token<'_>) -> &'r str {
    apply(token, |token| token.text)
}

pub fn by_a_bound<'r>(token: &'r mut Token<'_>) -> &'r str {
    apply_mut(token, |token| name_of(token))
}

pub fn at_a_written_type(text: &str) -> usize {
    at_token(&Token { text, line: 0 }, |token| token.text)
}

pub fn indexed(words: &RefCell<Vec<&str>>) -> usize {
    Ref::map(words.borrow(), |all| &all[0]).len()
}

pub fn beside_a_variable<'r, T>(pair: &'r (T, &str)) -> &'r str {
    apply(pair, |pair| pair.1)
}

pub fn beside_a_bound<'r, N: Named>(token: &'r Token<'_>, other: N) -> &'r str {
    apply(token, |token| if other.name().is_empty() { "" } else { token.text })
}

fn shaped<T, F: Fn(&T) -> &str>(read: F) -> F {
    read
}

pub fn called_directly(token: Token<'_>) -> usize {
    let read = shaped(|token: &Token<'_>| token.text);
    read(&token).len()
}

/// It doesn't need the bound, so it doesn't assume it.
pub fn in_a_dyn<'a>(token: &Token<'a>) -> u8 {
    let read: &dyn for<'r> Fn(&'r Token<'a>) -> &'r u8 = &|token| &token.line;
    *read(token)
}
