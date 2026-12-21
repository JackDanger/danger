// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a bound doesn't hold

struct L(Option<Box<L>>, *mut u8);
fn g<T: Send>() {}
fn main() -> u8 {
    g::<L>();
    0
}
