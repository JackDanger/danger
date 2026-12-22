// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::mem::MaybeUninit;

struct Ticket(u8);

fn loses(first: Ticket, second: Ticket, room: &mut MaybeUninit<Ticket>) {
    MaybeUninit::new(first);
    room.write(second);
}
