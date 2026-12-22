// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Bounds that share a supertrait agree on its associated types, and on nothing else.

trait Source {
    type Item;
}

trait Front: Source {
    fn first(&self) -> Self::Item;
}

trait Back: Source {
    fn last(&self) -> Self::Item;
}

trait Both: Front + Back {}

fn of_another_type<A: Front, B: Back>(back: &B) -> A::Item {
    back.last()
}

fn fixed_later<'a, T: Front + Back<Item = &'a u8>>(queue: &T) -> &'static u8 {
    queue.first()
}

fn through_dyn<'a>(queue: &dyn Both<Item = &'a u8>) -> &'static u8 {
    queue.last()
}
