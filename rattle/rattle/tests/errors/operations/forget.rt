// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::{mem, operations};

struct Ticket(u8);

fn loses(first: Ticket, second: Ticket) {
    mem::forget_linear(first);
    operations::forget(second);
}
