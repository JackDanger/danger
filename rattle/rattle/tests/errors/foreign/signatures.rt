// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

struct Point(i32, i32);

unsafe extern "C" {
    fn by_value(point: Point);
    fn slice() -> &'static [u8];
    fn text(text: &str);
    fn array(bytes: [u8; 4]);
    fn tuple(pair: (u8, u8));
    fn generic(value: &impl Copy);
    fn callback(function: fn());
    fn optional() -> Option<*const u8>;
    safe fn main() -> u8;
}

#[rust_path = "a"]
extern "Rust" {
    type Opaque;

    fn lasting(text: &'static str);
    fn raw(pointer: *const Point);
    fn borrowing(function: extern "C" fn(&u8));
    fn ours(point: &Point);
    fn many(values: &[Opaque]);
    fn inner(value: &Opaque) -> &Opaque;
    fn unique(value: &mut u8) -> &mut u8;
}
