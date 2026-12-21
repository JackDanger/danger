// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 03 02 01 10 00 11 99 01 12 02 20 21 22 23 99 30 33 34 67 32 31 returns 0

mod support;
use support::*;

#[derive(Clone, Copy)]
enum V {}
fn u(r: Result<u32, V>) -> u32 {
    let Ok(x) = r;
    x
}
const K: u8 = 255;
fn k(x: u8) -> u32 {
    match x {
        0..=254 => 1,
        K => 2,
    }
}
fn t() {
    say(u(Ok(3)));
    say(k(255));
    let mut n = 0u32;
    match 1u8 {
        1 | 2
            if {
                n += 1;
                false
            } => {}
        _ => {}
    }
    say(n);
    let mut i = 0u32;
    while let Some(l) = Some(L(i))
        && L(10 + i).get() < 12
    {
        i += 1;
        if i == 1 {
            continue;
        }
        end();
    }
    if L(20).get() == 0 || L(21).get() == 21 && L(22).get() == 0 {
    } else if let None = Some(&L(23)) {
    } else {
        end();
    }
    let mut arr = [L(30), L(31)];
    let s: &mut [L] = &mut arr;
    let mut c = || {
        s[0] = L(32);
    };
    c();
    let mut m = 0u32;
    let d: &mut dyn FnMut(L) = &mut |l| m += l.get();
    d(L(33));
    d(L(34));
    say(m);
}
fn main() -> u8 {
    t();
    0
}
