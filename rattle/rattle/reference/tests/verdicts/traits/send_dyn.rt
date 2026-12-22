// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a bound doesn't hold

trait A {}
fn g<T: Send>() {}
fn main() -> u8 {
    g::<Box<dyn A>>();
    0
}
