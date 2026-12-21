// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 11

fn list() -> &'static [u8] { &[5, 6] }

// If the array were in `list`'s frame, this would overwrite it.
fn clobber(junk: [u8; 512]) -> u8 { junk[511] - 200 }

fn main() -> u8 {
    let items = list();
    clobber([200; 512]) + items[0].wrapping_add(items[1])
}
