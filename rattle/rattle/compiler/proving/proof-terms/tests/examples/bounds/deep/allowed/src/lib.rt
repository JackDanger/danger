// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls through nested impls, under `specs/Allows.antt`. Each runs out of memory if its proof grows exponentially.

pub trait Wide {
    fn a();
    fn b();
    fn c();
    fn d();
    fn e();
    fn f();
    fn generic<X: Copy>(it: X) -> X;
}

pub struct Layer<T>(T);

impl Wide for u8 {
    fn a() {}

    fn b() {}

    fn c() {}

    fn d() {}

    fn e() {}

    fn f() {}

    fn generic<X: Copy>(it: X) -> X {
        it
    }
}

impl<T: Wide> Wide for Layer<T> {
    fn a() {}

    fn b() {}

    fn c() {}

    fn d() {}

    fn e() {}

    fn f() {}

    fn generic<X: Copy>(it: X) -> X {
        T::generic(it)
    }
}

type Five<T> = Layer<Layer<Layer<Layer<Layer<T>>>>>;
type Deep<T> = Five<Five<T>>;

fn first<T: Wide>() {
    T::a()
}

pub fn layers() {
    first::<Deep<u8>>()
}

pub fn over_a_bound<S: Wide, T: Wide>() {
    first::<Deep<T>>();
    first::<Deep<u8>>()
}

pub fn may_allocate<T: Wide>() {
    first::<Deep<T>>()
}

pub fn may_write<T: Wide>() {
    first::<Deep<T>>()
}

pub fn in_a_closure<T: Wide>() {
    let call = || first::<Deep<T>>();
    call()
}
