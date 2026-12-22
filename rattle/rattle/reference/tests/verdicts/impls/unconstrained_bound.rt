// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: an impl's parameter is unconstrained

trait B<T> {}
trait A {}
impl<T, U: B<T>> A for U {}
fn main() -> u8 { 0 }
