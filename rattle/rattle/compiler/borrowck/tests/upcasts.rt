// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// An upcast keeps each `for<..>` in its bound's arguments.

trait Takes<F> {}
trait Always: Takes<fn(&u8)> {}
trait Once: Takes<fn(&'static u8)> {}

fn unused_lifetime(it: &dyn Always) -> &dyn Takes<for<'a, 'b> fn(&'a u8)> { it }
fn bad_more_general(it: &dyn Once) -> &dyn Takes<fn(&u8)> { it }
fn bad_less_general<'a>(it: &'a dyn Always) -> &'a dyn Takes<fn(&'static u8)> { it }
