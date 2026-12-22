// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Two `dyn`s can't pass each other values of the types that they hide.

trait Container {
    type Item;

    fn take(&self) -> Self::Item;
    fn put(&self, item: Self::Item);
}

trait Bag: Container {}

trait Compare<Other> {
    fn same(&self, other: &Other) -> bool;
}

trait Key: Compare<Self> {}

fn swap_items(first: &dyn Bag, second: &dyn Bag) {
    second.put(first.take());
}

fn compare(first: &dyn Key, second: &dyn Key) -> bool {
    first.same(second)
}
