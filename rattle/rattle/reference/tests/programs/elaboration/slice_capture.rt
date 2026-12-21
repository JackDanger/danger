// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 02 returns 0

mod support;
use support::*;

fn t() {
    let arr = [1u32, 2];
    let c;
    {
        let sl: &[u32] = &arr;
        c = || sl[1];
    }
    say(c());
}
fn main() -> u8 {
    t();
    0
}
