// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 02 01 01 08 99 04 returns 0

mod support;
use support::*;

fn t() {
    let l = L(1);
    let b: Box<dyn FnOnce(L) -> u32 + Drop> = Box::new(move |_| l.get());
    say(b(L(2)));
    let l = L(4);
    let f: Box<dyn Fn() -> u32 + Drop> = Box::new(move || l.get());
    say(f() + f());
    end();
}
fn main() -> u8 {
    t();
    0
}
