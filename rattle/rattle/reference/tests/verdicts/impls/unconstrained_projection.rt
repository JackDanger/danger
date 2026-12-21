// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: an impl's parameter is unconstrained

trait B {
    type X;
}
trait A {}
impl<T: B> A for (T::X,) {}
fn main() -> u8 { 0 }
