// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[derive(Clone, Copy)]
pub struct Inner<T>(pub T);

#[derive(Drop)]
pub struct Outer<T> {
    pub inner: Inner<T>,
}
