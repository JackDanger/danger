// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 99 01 03 02 99 returns 0

mod support;
use support::*;

fn main() -> u8 {
    if let E::A(x, _) = (*Box::new((L(3), E::A(L(1), L(2))))).1 {
        end();
    }
    end();
    0
}
