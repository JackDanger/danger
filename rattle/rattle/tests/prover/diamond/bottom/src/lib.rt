// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![total]

#[derive(Clone, Copy)]
pub struct Inner {
    pub value: u8,
}

#[derive(Clone, Copy)]
pub struct Outer {
    pub inner: Inner,
}

pub fn wrap(value: u8) -> Outer
    ensures { result.inner.value ≡ value }
{
    Outer { inner: Inner { value } }
}

pub fn unwrap(outer: Outer) -> u8
    ensures { result ≡ outer.inner.value }
{
    outer.inner.value
}

pub fn same(value: u8) -> u8
    ensures { result ≡ value }
{
    value
}

pub trait Marked {
    fn mark(&self) {}
}

/// Its `mark` has a contract, but is in no interface.
impl Marked for Outer {}
