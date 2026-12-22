// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The topics' grammars, whose programs have `#![dialect(..)]`.
//!
//! A program is many small cases, each of which runs in a process of its own. A topic gives two rules:
//! `part`, the items that a case uses, and `run`, its body. Both take the case's number, and a part
//! lies in either crate.

mod captures;
mod comparisons;
mod constants;
mod files;
mod foreign;
mod futures;
mod inference;
mod library;
mod lifetimes;
mod macros;
mod named;
mod names;
mod numbers;
mod objects;
mod opaque;
mod order;
mod patterns;
mod pointers;
mod text;
mod threads;
mod values;

/// The rules that every topic has.
pub const RULES: &str = "
case:
    $home part@id { use support::*; $part-@id*1 } $nothing*0 mod case@id { use support::*; use crate::part@id::*; pub fn run() { $run-@id*1 } }
home: mod mod
    pub mod
id: $N
nothing:
";

/// A topic's own rules.
#[partial]
pub fn rules(topic: &str) -> Option<&'static str> {
    match topic {
        "captures" => Some(captures::RULES),
        "comparisons" => Some(comparisons::RULES),
        "constants" => Some(constants::RULES),
        "files" => Some(files::RULES),
        "foreign" => Some(foreign::RULES),
        "futures" => Some(futures::RULES),
        "inference" => Some(inference::RULES),
        "library" => Some(library::RULES),
        "lifetimes" => Some(lifetimes::RULES),
        "macros" => Some(macros::RULES),
        "named" => Some(named::RULES),
        "names" => Some(names::RULES),
        "numbers" => Some(numbers::RULES),
        "objects" => Some(objects::RULES),
        "opaque" => Some(opaque::RULES),
        "order" => Some(order::RULES),
        "patterns" => Some(patterns::RULES),
        "pointers" => Some(pointers::RULES),
        "text" => Some(text::RULES),
        "threads" => Some(threads::RULES),
        "values" => Some(values::RULES),
        _ => None,
    }
}
