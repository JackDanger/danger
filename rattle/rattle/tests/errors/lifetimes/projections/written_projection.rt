// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

trait Lends<'a> {
    type Item;
}

fn lengthen<'a, T: Lends<'a>>(item: T::Item) -> <T as Lends<'static>>::Item {
    item
}
