// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The first step of Dekker's lock: raise a flag, and go in only if the other's is down.

use std::cell::UnsafeCell;
use std::marker::Owns;
use std::sync::atomic::{AtomicU32, Ordering};
use std::thread;

/// A contract sees just a name for it, and the same goes for `Visits`.
struct Flag(AtomicU32);

unsafe impl Owns for Flag {
    ghost Value = { specs.Model };
    ghost decode = { λ _ name. name };
    ghost definition = { specs.flag_definition Self-mir };
}

unsafe impl Sync for Flag {}

struct Visits(UnsafeCell<u8>);

unsafe impl Owns for Visits {
    ghost Value = { specs.Model };
    ghost decode = { λ _ name. name };
    ghost definition = { specs.visits_definition Self-mir };
}

unsafe impl Sync for Visits {}

/// One thread's right to try once. It exists only in proofs.
struct Ticket {}

unsafe impl Owns for Ticket {
    ghost Value = { specs.Model };
    ghost decode = { λ _ names. names };
    ghost definition = { specs.ticket_definition };
}

unsafe impl Send for Ticket {}

#[total]
fn set_up() -> (Flag, Flag, Visits, Ticket, Ticket)
    ensures {
        let (left, right, visits, first, second) = result in
        let tickets : _ × _ = (first, second) in
        tickets ≡ (specs.ticket_for left right visits, specs.ticket_for right left visits)
    }
{
    let left = Flag(AtomicU32::new(0));
    let right = Flag(AtomicU32::new(0));
    (left, right, Visits(UnsafeCell::new(0)), Ticket {}, Ticket {})
}

/// With only release and acquire, both threads could read 0, and so race.
#[total]
fn try_to_visit(own: &Flag, other: &Flag, visits: &Visits, ticket: Ticket)
    requires { ticket ≡ specs.ticket_for own.now other.now visits.now }
{
    let Ticket {} = ticket;
    own.0.store(1, Ordering::SeqCst);
    if other.0.load(Ordering::SeqCst) == 0 {
        unsafe { *visits.0.get() += 1 };
    }
}

#[total]
fn tear_down(left: Flag, right: Flag, visits: Visits) -> u8
    ensures { result ≤ 1 }
{
    left.0.into_inner();
    right.0.into_inner();
    visits.0.into_inner()
}

#[total]
fn main() -> u8
    ensures { result ≡ 0 }
{
    let (left, right, visits, first, second) = set_up();
    thread::join(
        ||
            requires { first ≡ specs.ticket_for left.now right.now visits.now }
            total_if { ⊤ }
        {
            try_to_visit(&left, &right, &visits, first)
        },
        ||
            requires { second ≡ specs.ticket_for right.now left.now visits.now }
            total_if { ⊤ }
        {
            try_to_visit(&right, &left, &visits, second)
        },
    );
    if tear_down(left, right, visits) <= 1 { 0 } else { 1 }
}
