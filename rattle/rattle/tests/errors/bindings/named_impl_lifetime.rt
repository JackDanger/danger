// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

trait Keep<'a> {
    fn keep(it: &'a u8) -> &'static u8;
}

impl Keep<'static> for u8 as Forever {
    fn keep(it: &'static u8) -> &'static u8 {
        it
    }
}

fn keep<'a, T: Keep<'a>>(it: &'a u8) -> &'static u8 {
    T::keep(it)
}

fn dangle() -> &'static u8 {
    let local = 1;
    keep::<Forever>(&local)
}
