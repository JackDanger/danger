// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

trait I {
    type Item;
}
trait II {
    type Item;
    type It: I<Item = Self::Item>;
}
fn h<T: II<Item = u8>>(x: <T::It as I>::Item) -> u8 { x }
fn main() -> u8 { 0 }
