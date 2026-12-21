// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 02 03 02 03 02 03 01 04 98 07 06 08 06 07 06 08 06 05 returns 0

mod support;
use support::*;

async fn a(p: L) -> u32 {
    do {
        let k = L(7);
        Pause(false).await;
        5
    } finally {
        let z = L(8);
        say(p.get());
    }
}
fn r() -> L {
    let o = L(1);
    let mut i = 0u32;
    loop {
        do {
            let k = L(2);
            i += 1;
            if i == 1 {
                continue;
            }
            if i == 3 {
                return L(4);
            }
        } finally {
            let z = L(3);
        }
    }
}
fn main() -> u8 {
    r();
    run(1, a(L(6)));
    run(2, a(L(6)));
    0
}
