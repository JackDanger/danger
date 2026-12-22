// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a bound doesn't hold

fn g<T: Copy>() {}
fn main() -> u8 {
    g::<(u8, &mut u8)>();
    0
}
