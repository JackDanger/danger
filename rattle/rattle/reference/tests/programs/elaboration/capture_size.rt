// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 8

fn size<F>(_: &F) -> u8 {
    core::mem::size_of::<F>() as u8
}
fn main() -> u8 {
    let p = (1u8, 2u8);
    let r = &p;
    let c = || r.0 + r.1;
    size(&c)
}
