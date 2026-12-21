// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A goal knows whether a drop under a flag ran.

pub struct Clear<'a>(&'a mut u8);

impl<'a, level l> Drop<l> for Clear<'a> logic l {
    ghost dropped = { λ it. Lift {0, l} (it.field-0.new ≡ 0) };

    fn drop(&mut self) {
        *self.0 = 0;
    }
}

pub fn keep_or_clear<'a>(keeps: bool, clear: Clear<'a>) -> Option<Clear<'a>>
    ensures { keeps ≡ false → clear.field-0.new ≡ 0 }
{
    if keeps { Some(clear) } else { None }
}

pub fn in_a_loop<'a>(mut turns: u8, clear: Clear<'a>) {
    let mut kept = Some(clear);
    let mut taken;
    while turns > 0 {
        taken = kept;
        kept = None;
        turns -= 1;
    }
}

pub struct Ticket(u8);

impl Drop for Ticket {
    fn drop(&mut self) {}
}

fn spend(ticket: Ticket) {}

/// At the loop's head the ticket is the first one, or what is left of a later one.
pub fn set_and_moved_in_a_loop(mut again: bool) {
    let mut ticket = Ticket(1);
    while again {
        ticket = Ticket(2);
        spend(ticket);
        again = false;
    }
}
