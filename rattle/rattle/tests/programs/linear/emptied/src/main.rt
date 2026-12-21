// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A map and a list of linear values end once they are empty.

use std::collections::{HashMap, LinkedList};

struct Ticket(u8);

fn end(ticket: Option<Ticket>) -> u8 {
    match ticket {
        Some(Ticket(number)) => number,
        None => 0,
    }
}

fn main() -> u8 {
    let mut list = LinkedList::new();
    list.push_back(Ticket(3));
    let first = end(list.pop_front());
    list.destroy_empty();

    let mut map = HashMap::new();
    end(map.insert(1u8, Ticket(4)));
    let second = end(map.remove(&1));
    if !map.is_empty() {
        abort();
    }
    map.destroy_empty();
    first ^ second
}
