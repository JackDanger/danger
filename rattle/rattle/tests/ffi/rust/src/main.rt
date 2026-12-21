// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls `extern "Rust"` functions. It exits with the number of the first check that fails.

use std::thread;

#[rust_path = "std"]
extern "Rust" {
    #[rust_name = "string::String"]
    type Text: Drop;

    #[rust_name = "string::String::from"]
    fn new_text(start: &str) -> Text;

    #[rust_name = "string::String::push_str"]
    fn push(to: &mut Text, more: &str);

    #[rust_name = "string::String::as_str"]
    fn as_str(text: &Text) -> &str;

    #[rust_name = "cmp::PartialEq::eq"]
    fn are_equal(left: &str, right: &str) -> bool;

    #[rust_name = "process::exit"]
    #[unconfined]
    fn exit(status: i32) -> !;
}

#[rust_path = "helpers"]
extern "Rust" {
    type Counted: Drop + Send + Sync;

    #[rust_name = "Counted::new"]
    fn counted(value: u32) -> Counted;

    #[rust_name = "Counted::get"]
    fn get(counted: &Counted) -> &u32;

    #[rust_name = "Counted::absorb"]
    fn absorb(counted: &mut Counted, other: Counted);

    fn live() -> usize;
    fn negate(value: i8, flag: &mut bool) -> i8;
    fn reverse(values: &mut [u16]);
    fn spill(a: u8, b: i16, c: u32, d: i64, e: usize, split: &[u8], x: f32, last: i8, y: f64) -> bool;
    fn catches_panic() -> bool;
}

#[derive(Drop)]
struct Pair {
    first: Counted,
    second: Option<Counted>,
}

fn check(number: i32, holds: bool) {
    if !holds {
        exit(number);
    }
}

fn discard<T: Drop>(_value: T) {}

fn main() -> u8 {
    let mut text = new_text("é, ");
    push(&mut text, "");
    push(&mut text, "two");
    check(1, are_equal(as_str(&text), "é, two") && !are_equal(as_str(&text), "é"));

    {
        let mut sum = counted(1);
        absorb(&mut sum, counted(2));
        check(2, *get(&sum) == 3 && live() == 1);
    }
    check(3, live() == 0);

    let pair = Pair { first: counted(4), second: Some(counted(5)) };
    check(4, live() == 2);
    thread::spawn(move || discard(pair)).join();
    check(5, live() == 0);

    let mut flag = false;
    check(6, negate(5, &mut flag) == -5 && flag);

    let mut values = [1, 2, 3];
    reverse(&mut values);
    check(7, values[0] == 3 && values[2] == 1);

    check(8, spill(1, -2, 3, -4, 5, &[6, 7], 8.5, -9, 10.5));
    check(9, catches_panic());
    0
}
