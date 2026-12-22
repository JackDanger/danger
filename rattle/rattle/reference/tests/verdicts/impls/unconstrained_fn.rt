// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: an impl's parameter is unconstrained

trait A {}
impl<T, F: Fn(T)> A for F {}
fn main() -> u8 { 0 }
