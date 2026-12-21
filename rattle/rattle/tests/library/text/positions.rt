// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

/// A difference at each position, on both sides of a word's edge.
fn main() {
    let plain = "a".repeat(18);
    for at in 0..18 {
        let other = format!("{}é{}", &plain[..at], "A".repeat(17 - at));
        let mut broken = plain.clone().into_bytes();
        broken[at] = 0x80;
        let valid = std::str::from_utf8(&broken).map_err(|error| error.valid_up_to());
        assert!(other.chars().count() == 18);
        println!("{:?} {:?} {valid:?}", plain.cmp(&other), plain[..at].cmp(&other[..at]));
    }
}
