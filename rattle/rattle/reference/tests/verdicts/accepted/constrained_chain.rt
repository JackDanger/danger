// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

trait B {
    type X;
}
trait A {}
impl<V, U: B<X = V>, T: B<X = U>> A for T {}
fn main() -> u8 { 0 }
