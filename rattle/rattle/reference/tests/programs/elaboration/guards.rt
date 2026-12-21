// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 99 03 02 01 06 99 05 04 99 returns 0

mod support;
use support::*;

fn t() {
    match L(1) {
        a if let Some(b) = Some(L(2))
            && let 3 = L(3).get() =>
        {
            end()
        }
        _ => {}
    }
    match E::A(L(4), L(5)) {
        E::A(a, _) if a.get() == 0 => {}
        E::A(_, b)
            if let Some(c) = Some(L(6))
                && b.get() == 0 => {}
        E::A(ref a, b) if (|| a.get() + b.get())() == 9 => end(),
        _ => {}
    }
    end();
}
fn main() -> u8 {
    t();
    0
}
