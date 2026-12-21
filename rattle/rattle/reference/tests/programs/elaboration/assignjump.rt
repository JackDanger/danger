// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 02 01 08 09 01 02 08 09 04 03 returns 0

mod support;
use support::*;

fn slot<T>(o: &mut Option<T>) -> &mut T {
    match o {
        Some(x) => x,
        None => loop {},
    }
}
fn a() {
    let mut x = [(L(8), L(9))];
    x[if y() { return } else { 0 }] = (L(1), L(2));
}
fn b() {
    let mut x = [S { a: L(8), b: L(9), n: 0 }];
    x[if y() { return } else { 0 }] = S { a: L(1), b: L(2), n: 0 };
}
fn c() {
    let a = L(3);
    let z = L(4);
    let mut o = None;
    *slot(if y() { return } else { &mut o }) = move || a.get();
}
fn t() {
    a();
    b();
    c();
}
fn main() -> u8 {
    t();
    0
}
