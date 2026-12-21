// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each field has drop flags of its own, and a proof doesn't list their settings.

pub struct Ticket(u8);

impl Drop for Ticket {
    fn drop(&mut self) {}
}

#[derive(Drop)]
pub struct Row(
    Option<Ticket>,
    Option<Ticket>,
    Option<Ticket>,
    Option<Ticket>,
);

#[derive(Drop)]
pub struct Hall(Row, Row, Row);

fn spend(_ticket: Ticket) {}

fn is_due() -> bool {
    true
}

macro_rules! spend_due {
    ($($seat:expr),*) => {
        $(if is_due() && let Some(ticket) = $seat {
            spend(ticket);
        })*
    };
}

macro_rules! spend_rows {
    ($($row:expr),*) => {
        $(spend_due!($row.0, $row.1, $row.2, $row.3);)*
    };
}

pub fn in_turn(hall: Hall) {
    spend_rows!(hall.0, hall.1, hall.2);
}

pub fn before_a_loop(hall: Hall) {
    spend_rows!(hall.0, hall.1, hall.2);
    while is_due() {}
}

/// The loan ends while the flags are still open.
pub fn beside_a_loan(hall: Hall) -> u8 {
    let mut count = 0;
    let both = (&mut count, hall);
    spend_rows!(both.1.0, both.1.1, both.1.2);
    *both.0 = 1;
    count
}

#[derive(Drop)]
pub struct Pass {
    ticket: Ticket,
    rides: u8,
    ghost is_few: { rides < 10 },
}

/// The invariant is broken only where the enum was unpacked.
pub fn out_of_a_pass(pass: Option<Pass>) {
    if is_due()
        && let Some(Pass { ticket, .. }) = pass
    {
        spend(ticket);
    }
    while is_due() {}
}
