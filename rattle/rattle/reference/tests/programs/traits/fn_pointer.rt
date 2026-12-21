// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 0

fn g<A, R, F: Fn(A) -> R>(_: &F) -> Option<R> { None }
fn f(x: u8) -> bool { true }
fn main() -> u8 {
    let p: fn(u8) -> bool = f;
    let _: Option<bool> = g(&p);
    0
}
