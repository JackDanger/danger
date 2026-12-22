// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: two impls overlap

trait A {}
impl<T> A for (T, u8) {}
impl<T> A for (u8, T) {}
fn main() -> u8 { 0 }
