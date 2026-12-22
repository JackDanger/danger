// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 01 02 99 07 99 06 05 03 04 01 02 returns 0

mod support;
use support::*;

fn a() {
    let (_a, Some(_b), _) = (L(1), None::<L>, &L(2)) else {
        end();
        return;
    };
}
fn t() {
    a();
    let (_a, _) = (L(1), &L(2)) else { return };
    let (_b, _) = (L(3), &L(4));
    let x;
    let z = L(6);
    if y() {
        x = L(5);
    }
    let _ = L(7);
    end();
}
fn main() -> u8 {
    t();
    0
}
