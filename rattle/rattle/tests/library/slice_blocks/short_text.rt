// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! Short texts that differ at each place, as wholes, prefixes, suffixes and keys.

use std::cmp::Ordering::{Greater, Less};

fn main() {
    let (mut checks, mut wrong) = (0, 0);
    for len in 0..=20 {
        let needle = "m".repeat(len);
        for extra in [0, 1, 9] {
            let text = format!("{needle}{}", "x".repeat(extra));
            let back = format!("{}{needle}", "x".repeat(extra));
            wrong += (!text.starts_with(&needle) || !back.ends_with(&needle)) as u32;
            wrong += (extra > 0 && (needle.starts_with(&text) || needle.cmp(&text) != Less)) as u32;
            wrong += ((text.as_str() == needle.as_str()) != (extra == 0)) as u32;
            checks += 3;

            for at in 0..len {
                let mut other = needle.clone().into_bytes();
                for (byte, order) in [(b'a', Greater), (b'z', Less)] {
                    other[at] = byte;
                    let other = std::str::from_utf8(&other).unwrap();
                    wrong += (text.starts_with(other) || back.ends_with(other)) as u32;
                    wrong += (text.strip_prefix(other).is_some() || back.strip_suffix(other).is_some()) as u32;
                    wrong += (text.as_str().cmp(other) != order || (text.as_str() < other) != (order == Less)) as u32;
                    wrong += (text.cmp(&other.to_string()) != order) as u32;
                    wrong += (text.as_str() == other || other == text.as_str()) as u32;
                    checks += 5;
                }
            }
        }
    }
    println!("{checks} checks, {wrong} wrong");
    println!("{} {}", "identifier_12".starts_with("identifier_1"), "é".cmp("z") == Greater);
}
