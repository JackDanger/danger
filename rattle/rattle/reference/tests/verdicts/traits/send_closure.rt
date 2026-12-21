// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a bound doesn't hold

fn g<T: Send + Copy>(_: T) {}
fn main() -> u8 {
    let p = 0usize as *const u8;
    g(move || {
        let _q = p;
    });
    0
}
