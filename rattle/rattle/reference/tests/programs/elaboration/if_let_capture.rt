// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 01 02 99 02 99 01 02 99 01 01 02 99 02 99 01 99 01 02 returns 0

mod support;
use support::*;

fn a() {
    let p = (L(1), L(2));
    {
        let c = move || if let (_, x) = p {};
    }
    end();
}
fn b() {
    let p = (L(1), L(2));
    {
        let c = move || match p {
            (_, x) => {}
        };
    }
    end();
}
fn c() {
    let p = (L(1), L(2));
    {
        let c = move || {
            let (_, x) = p else { return };
        };
    }
    end();
}
fn d() {
    let p = (L(1), L(2));
    {
        let c = || {
            while let (_, x) = p {
                break;
            }
        };
    }
    end();
}
fn e() {
    let p = (L(1), L(2));
    {
        let c = move || match 0u8 {
            _ if let _ = p.1 => {}
            _ => {}
        };
    }
    end();
}
fn f() {
    let p = (L(1), L(2));
    {
        let c = move || match p {
            _ => {}
        };
    }
    end();
}
fn t() {
    a();
    b();
    c();
    d();
    e();
    f();
}
fn main() -> u8 {
    t();
    0
}
