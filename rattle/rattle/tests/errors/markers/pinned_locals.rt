// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A borrow pins a variable from then on, and `let pin` from the start, unless its type is `Unpin`.

#[derive(Drop)]
struct Fixed(u8);

impl !Unpin for Fixed {}

#[derive(Drop)]
struct Timed {
    pin inner: Fixed,
    ticks: u8,
}

fn keep<T>(_: &pin mut T) {}

fn change<T>(_: &mut T) {}

fn moved(mut fixed: Fixed) -> Fixed {
    keep(&pin mut fixed);
    fixed
}

fn generic<T: Drop>(mut value: T) {
    keep(&pin mut value);
    change(&mut value);
}

fn in_the_next_turn(mut fixed: Fixed) {
    loop {
        change(&mut fixed);
        keep(&pin mut fixed);
    }
}

fn beside_a_free_part(mut pair: (u8, Fixed)) {
    keep(&pin mut pair);
    change(&mut pair.1);
}

fn declared(timed: Timed) {
    let pin mut timed = timed;
    keep(&pin mut timed);
    change(&mut timed.inner);
}

fn captured(fixed: Fixed) {
    let pin mut fixed = fixed;
    keep(&pin mut fixed);
    let _takes = move || drop(fixed);
}

struct Borrowing<'a>(&'a u8, Fixed);

impl Unpin for Borrowing<'static> {}

fn only_if_static<'a>(pin mut value: Borrowing<'a>) -> Borrowing<'a> {
    keep(&pin mut value);
    value
}

fn end(pin _fixed: Fixed) {}

fn through_a_pointer(mut fixed: Fixed) {
    keep(&pin mut fixed);
    let mut pointer = end;
    pointer = |it| core::mem::forget(it);
    pointer(fixed);
}

async fn end_later(pin _fixed: Fixed) {}

fn never_ended(mut fixed: Fixed) {
    keep(&pin mut fixed);
    core::mem::forget(end_later(fixed));
}

// These are accepted.

#[linear]
async fn ended(mut fixed: Fixed) {
    keep(&pin mut fixed);
    end_later(fixed).await;
}

fn may_move<T: Unpin>(mut value: T) -> T {
    keep(&pin mut value);
    change(&mut value);
    value
}

fn only_a_free_part(mut pair: (u8, Fixed)) -> (u8, Fixed) {
    keep(&pin mut pair.0);
    pair
}

fn plain_field(timed: Timed) {
    let pin mut timed = timed;
    keep(&pin mut timed);
    change(&mut timed.ticks);
}
