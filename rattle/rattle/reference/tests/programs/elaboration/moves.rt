// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 02 01 03 05 99 08 07 99 16 15 13 14 70 70 70 70 06 04 18 17 99 19 16 14 19 20 11 12 09 10 returns 0

mod support;
use support::*;

fn p((a, _): (L, L), _: L, b: L) {
    end()
}
fn t() {
    let mut s = S { a: L(1), b: L(2), n: 0 };
    let mut i = 0u32;
    while i < 2 {
        eat(s.b);
        s.b = L(3 + i);
        s.a = L(5 + i);
        i += 1;
    }
    let mut e = E::B { x: L(7), y: Some(L(8)) };
    if let E::B { y: Some(q), .. } = e {
        end();
    }
    e = E::A(L(9), L(10));
    let (Ok((a, b)) | Err((b, a))) = Err::<(L, L), (L, L)>((L(11), L(12)));
    p((L(13), L(14)), L(15), L(16));
    let c = e.clone();
    let d = s.clone();
    s;
    let r = 'x: loop {
        let k = L(17);
        loop {
            let m = L(18);
            break 'x L(19);
        }
    };
    end();
}
fn main() -> u8 {
    t();
    0
}
