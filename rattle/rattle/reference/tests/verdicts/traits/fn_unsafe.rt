// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a bound doesn't hold

fn g<F: Fn()>() {}
fn main() -> u8 {
    g::<unsafe fn()>();
    0
}
