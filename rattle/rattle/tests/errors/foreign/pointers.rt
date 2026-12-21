// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[repr(C)]
struct Holder<T>(T);

unsafe extern "C" {
    fn holds(holder: Holder<Option<u8>>);
    fn risky();
}

extern "C" fn callback() {}

fn plain() {}

fn as_plain() -> fn() {
    callback
}

fn as_extern() -> extern "C" fn() {
    plain
}

fn as_safe() -> extern "C" fn() {
    risky
}

fn unmarked(pointer: unsafe extern "C" fn()) {
    pointer();
}

fn by_value<T>(pointer: extern "C" fn(Holder<T>), value: T) {
    pointer(Holder(value));
}

fn dangles(pointer: extern "C" fn(&u8) -> &u8) -> &'static u8 {
    let local = 0;
    pointer(&local)
}

fn lengthens<'a>(pointer: extern "C" fn() -> &'a u8) -> &'static u8 {
    pointer()
}
