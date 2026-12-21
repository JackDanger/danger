// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 81 81 81 80 80 81 02 99 03 01 returns 0

mod support;
use support::*;

fn t() {
    let mut n = 1u32;
    let mut w = W(&raw mut n);
    unsafe {
        **w = 2;
    }
    let mut w = W(&mut n);
    **w = 3;
    let mut w = W((1u8, 2u8));
    let (a, ref mut b) = *w;
    let (ref a, _) = *w;
    let _ = *w;
    let p = &raw mut (*w).0;
    let p = &raw const w.0;
    let b = Box::new(Box::new(L(1)));
    let l = **b;
    let mut c = Box::new(L(2));
    *c = L(3);
    end();
}
fn main() -> u8 {
    t();
    0
}
