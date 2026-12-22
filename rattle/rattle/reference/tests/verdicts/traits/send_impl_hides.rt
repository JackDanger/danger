// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a bound doesn't hold

struct W<T>(T);
unsafe impl Send for W<u8> {}
fn g<T: Send>() {}
fn main() -> u8 {
    g::<W<u16>>();
    0
}
