// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total calls through nested impls. Each reaches antt's step limit if its proof grows exponentially.

#![total]

mod kinds;

pub trait Wide {
    fn a();
    fn b();
    fn c();
    fn d();
    fn e();
    fn f();
    fn g();
    fn h();
    fn i();
    fn j();
    fn k();
    fn l();
}

pub struct Layer<T>(T);

impl Wide for u8 {
    fn a() {}
    fn b() {}
    fn c() {}
    fn d() {}
    fn e() {}
    fn f() {}
    fn g() {}
    fn h() {}
    fn i() {}
    fn j() {}
    fn k() {}
    fn l() {}
}

impl<T: Wide> Wide for Layer<T> {
    fn a() {}
    fn b() {}
    fn c() {}
    fn d() {}
    fn e() {}
    fn f() {}
    fn g() {}
    fn h() {}
    fn i() {}
    fn j() {}
    fn k() {}
    fn l() {}
}

type Deep<T> = Layer<Layer<Layer<Layer<Layer<Layer<T>>>>>>;

fn first<T: Wide>() {
    T::a()
}

pub fn layers() {
    first::<Deep<u8>>()
}

pub fn over_a_bound<T: Wide>() {
    first::<Deep<T>>()
}

#[partial]
#[never_panics]
pub fn only_never_panics<T: Wide>() {
    first::<Deep<T>>()
}

pub async fn in_a_future<T: Wide>() {
    first::<Deep<T>>();
    first::<Deep<u8>>()
}

async fn later<T: Wide>() {
    T::a()
}

pub async fn awaited() {
    later::<Deep<u8>>().await
}
