// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 98 04 05 06 99 98 03 02 01 07 05 06 04 99 03 02 01 98 09 10 08 07 05 06 04 99 03 02 01 09 10 08 07
//= 05 06 04 04 99 returns 0

mod support;
use support::*;

async fn inner(a: L, _: L) -> u32 {
    let k = L(3);
    Pause(false).await;
    k.get()
}
async fn outer(p: L, (q, _): (L, L)) -> u32 {
    let arr = [[1u32, 2], [3, 4]];
    let i = 1usize;
    let t = (L(7), arr[i][(inner(L(1), L(2)).await - 2) as usize]);
    let late = L(8);
    f3(L(9), L(10).get(), {
        Pause(false).await;
        0
    });
    t.1
}
fn t() {
    let mut n = 0u32;
    while n < 4 {
        run(n, outer(L(4), (L(5), L(6))));
        end();
        n += 1;
    }
}
fn main() -> u8 {
    t();
    0
}
