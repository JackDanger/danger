// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 01 02 02 01 01 02 01 99 01 03 04 02 03 01 02 02 99 01 60 01 99 returns 0

mod support;
use support::*;

fn a() {
    let mut a = L(1);
    let b = L(2);
    let c = move || {
        a = b;
    };
}
fn b() {
    let a = L(1);
    let b = L(2);
    let c = move || match a {
        _ if b.get() == 0 => {}
        z => {}
    };
}
fn c() {
    let a = L(1);
    let b = L(2);
    let c = move || match a {
        z if b.get() == 0 => {}
        _ => {}
    };
}
fn d() {
    let a = [L(1)];
    {
        let c = move || {
            let _ = a[0];
        };
    }
    end();
}
fn e() {
    let a = (L(1), L(2), L(3));
    let b = L(4);
    let c = move || {
        a.2.get();
        b.get();
        a.0.get();
    };
}
fn f() {
    let a = (L(1), L(2));
    let b = L(3);
    let c = move || {
        let d = || {
            b.get();
            a.1.get()
        };
        a.0.get();
    };
}
fn g() {
    let g = G(L(1), 2);
    {
        let c = move || g.1;
        say(c());
    }
    end();
    {
        let c = move || g.0.get();
        say(c());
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
    g();
}
fn main() -> u8 {
    t();
    0
}
