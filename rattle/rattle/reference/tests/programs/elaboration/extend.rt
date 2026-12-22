// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 08 10 11 80 80 99 20 99 21 18 17 16 15 14 13 12 09 07 06 05 04 03 02 01 returns 0

mod support;
use support::*;

#[derive(Clone, Copy)]
struct P<'a>(&'a L);
#[derive(Clone, Copy)]
enum Q {
    A(*const L),
}
impl Q {
    fn t() {
        let x = Self::A(&L(20));
        let z = Q::A(&L(21));
        end();
    }
}
fn t() {
    let p = P(&L(1));
    let q = Some(&L(2));
    let r = 'a: { &L(3) };
    let s = match 0u8 {
        _ => &L(4),
    };
    let t = unsafe { &L(5) };
    let u = &L(6) as *const L;
    let v = &*&L(7);
    let w = &(&L(8),).0;
    let x = &&L(9);
    let y = *&&L(10);
    let z = [&L(11); 1];
    let a = &*W(L(12));
    let b = &(&L(13),);
    let ref c = (&L(14),);
    let ref d = *&L(15);
    let e: &[L] = &[L(16)];
    let f = &[L(17)][0];
    let g: &L = &W(L(18));
    end();
    Q::t();
}
fn main() -> u8 {
    t();
    0
}
