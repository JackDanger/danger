// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 01 02 02 01 02 01 01 05 02 08 99 01 02 returns 0

mod support;
use support::*;

fn a() {
    f3(L(1), L(2).get(), if y() { return } else { 0 });
}
fn b() {
    f3(L(1), L(2).get(), if y() { return } else { 0 })
}
fn c() {
    let k = |_a: L, _b: u32, _c: u32| {};
    k(L(1), L(2).get(), if y() { return } else { 0 })
}
fn d() {
    let l = L(5);
    let k = |_a: L, _c: u32| eat(l);
    k(L(1), if y() { return } else { 0 });
}
fn t() {
    a();
    b();
    c();
    d();
    let mut x = 1u32;
    say(x + {
        x = 5;
        1
    });
    x += {
        x = 7;
        1
    };
    say(x);
    let s = S { n: 3, b: L(2), a: L(1) };
    end();
}
fn main() -> u8 {
    t();
    0
}
