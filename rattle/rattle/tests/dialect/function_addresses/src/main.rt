// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every function pointer is shown, compared and hashed by its address.

#![dialect(Rust)]

use std::collections::{BTreeSet, HashSet};
use std::ptr::fn_addr_eq;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Rule {
    test: fn(&str) -> bool,
    then: Option<fn(&mut u8, &u8)>,
}

fn is_empty(text: &str) -> bool {
    text.is_empty()
}

fn is_long(text: &str) -> bool {
    text.len() > 3
}

fn first(a: u8, _b: u8, _c: u8, _d: u8, _e: u8) -> u8 {
    a
}

fn main() {
    let empty = Rule {
        test: is_empty,
        then: None,
    };
    let long = Rule {
        test: is_long,
        then: None,
    };
    let wide: fn(u8, u8, u8, u8, u8) -> u8 = first;

    let expected = format!("Rule {{ test: {:p}, then: None }}", empty.test);
    println!("{} {}", format!("{empty:?}") == expected, format!("{wide:?}").starts_with("0x"));
    println!("{} {} {}", empty == empty, empty == long, (empty < long) != (long < empty));
    println!("{} {}", fn_addr_eq(wide, wide), fn_addr_eq(empty.test, wide));

    let rules = [empty, long, empty];
    println!("{} {}", HashSet::from(rules).len(), BTreeSet::from(rules).len());
}
