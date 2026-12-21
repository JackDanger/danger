// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure that owns or borrows something meets a `Builder`'s bounds, with no proof by hand.

use std::io;
use std::thread::{Builder, JoinHandle, Scope};

#[partial]
pub fn owns(bytes: Vec<u8>) -> io::Result<JoinHandle<Vec<u8>>> {
    Builder::new().spawn(move || bytes)
}

#[partial]
pub fn borrows<'env>(scope: &Scope<'env>, byte: &'env u8, boxed: Box<u8>) -> bool {
    match Builder::new().spawn_scoped(scope, move || *byte & Box::into_inner(boxed)) {
        Ok(_) => true,
        Err(_) => false,
    }
}

#[partial]
#[never_panics]
pub fn calm<'env>(scope: &Scope<'env>, byte: &'env u8) -> bool {
    match (Builder::new().spawn(|| 1u8), Builder::new().spawn_scoped(scope, move || *byte)) {
        (Ok(_), Ok(_)) => true,
        _ => false,
    }
}
