// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A function is refused exactly if its name starts with `bad`.

fn bad_changed_later(mut n: u8) -> u8 { &n + { n = 5; n } }
fn bad_added_to_itself(mut n: u8) { n += &n; }
fn read_at_once(mut n: u8) -> u8 { *&n + { n = 5; n } }
fn bad_assigned_later() -> (u8, ()) { let n: u8; (n, n = 5) }
