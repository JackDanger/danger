// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

trait A: Sync {}
fn g<T: Send>() {}
fn main() -> u8 {
    g::<Box<dyn A + Send>>();
    g::<&dyn A>();
    0
}
