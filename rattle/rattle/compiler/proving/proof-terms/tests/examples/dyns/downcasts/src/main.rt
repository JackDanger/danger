// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type with no parameters is `Any`, whatever its fields hold.

#![dialect(Rust)]

use std::any::Any;
use std::collections::BTreeMap;
use std::fmt::Debug;
use std::process::ExitCode;

struct Named {
    name: &'static str,
    seen: BTreeMap<&'static str, usize>,
}

struct Handler(Box<dyn Fn(u8) -> u8>);

enum Shown {
    Lent(&'static dyn Debug),
    Listed(&'static [u8]),
}

fn main() -> ExitCode {
    let all: [Box<dyn Any>; 3] = [
        Box::new(Named {
            name: "a",
            seen: BTreeMap::new(),
        }),
        Box::new(Handler(Box::new(|number| number))),
        Box::new(Shown::Listed(&[1])),
    ];
    let mut found = 0u8;
    for it in &all {
        if let Some(named) = it.downcast_ref::<Named>() {
            found |= (named.name.len() > named.seen.len()) as u8;
        } else if let Some(handler) = it.downcast_ref::<Handler>() {
            found |= (handler.0)(2);
        } else if let Some(Shown::Lent(lent)) = it.downcast_ref::<Shown>() {
            println!("{lent:?}");
        }
    }
    ExitCode::from(found)
}
