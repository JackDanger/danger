// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

struct L(u8, Option<Box<L>>);
fn g<T: Send>() {}
fn main() -> u8 {
    g::<L>();
    0
}
