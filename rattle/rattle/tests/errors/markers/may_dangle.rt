// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

struct Good<T>(T);

unsafe impl<#[may_dangle] T: Drop> Drop for Good<T> {
    fn drop(&mut self);
}

struct NeedsUnsafe<T>(T);

impl<#[may_dangle] T: Drop> Drop for NeedsUnsafe<T> {
    fn drop(&mut self);
}

struct NeedlessUnsafe<T>(T);

unsafe impl<T: Drop> Drop for NeedlessUnsafe<T> {
    fn drop(&mut self);
}
