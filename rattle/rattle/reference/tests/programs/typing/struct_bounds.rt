// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 8 returns 0

//! A struct's bound decides a literal's type.

trait Wide {}
impl Wide for u64 {}
struct Holder<T: Wide>(T);

fn main() -> u8 {
    let Holder(value) = Holder(1);
    show(&value);
    0
}

fn show<T>(_value: &T) {
    let _ = std::io::write(1, &[b'0' + core::mem::size_of::<T>() as u8, b'\n']);
}
