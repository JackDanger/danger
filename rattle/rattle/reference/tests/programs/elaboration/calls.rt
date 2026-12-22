// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 09 08 01 02 03 04 09 08 05 02 06 03 99 12 11 99 07 03 returns 0

mod support;
use support::*;

fn once<F: FnOnce(L, L) -> u32>(f: F) {
    say(f(L(8), L(9)))
}
fn t() {
    let a = L(1);
    let b = L(2);
    once(move |_, x| a.get() + b.get());
    let s = S { a: L(3), b: L(4), n: 5 };
    once(|x, _| {
        eat(s.b);
        s.n
    });
    let mut n = 0u32;
    let mut k = || {
        n += 1;
        n
    };
    k();
    say(k());
    let mut l = L(6);
    let mut m = move || {
        l = L(7);
    };
    m();
    let d: &dyn Fn(u32) -> u32 = &|x| x + n;
    say(d(1));
    let e = E::A(L(11), L(12));
    let z = || {
        if let E::A(_, q) = e {
            end();
        }
    };
    z();
    end();
}
fn main() -> u8 {
    t();
    0
}
