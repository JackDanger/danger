// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An interface's paths in its file, as a list and as columns.

use crate::fixture::{accepted, core, core_with, id};
use resolve::Interface;

/// The most parts that a path in columns has.
const BOUND: usize = 64;

/// The path of the innermost module, which has this many parts.
fn innermost(krate: &str, parts: usize) -> String {
    let mut path = format!("{krate}::ledge");
    for _ in 2..parts {
        path.push_str("::n");
    }
    path
}

/// The innermost module has `Egg`, which the root shows too.
fn nested(krate: &str, parts: usize, outermost: &str) -> Interface {
    let mut text = format!("pub use {}::Egg; {outermost} ledge {{", innermost("crate", parts));
    for _ in 2..parts {
        text.push_str("pub mod n {");
    }
    text.push_str("pub struct Egg;");
    for _ in 1..parts {
        text.push('}');
    }
    if krate == "core" {
        return core_with(&text);
    }
    Interface::new(&accepted(krate, &text, &[core()]), &pool::Pool::new(1))
}

/// How many paths in the file go through the outermost module, apart from that of `Egg`.
fn paths_through(krate: &str, file: &[u8]) -> usize {
    let count = |text: String| {
        let wanted = text.as_bytes();
        file.windows(wanted.len())
            .filter(|it| *it == wanted)
            .count()
    };
    count(format!("{krate}::ledge")).saturating_sub(count(String::from("::Egg")))
}

/// This gives that count.
fn reads_back(krate: &str, parts: usize, outermost: &str, egg: &str) -> usize {
    let made = nested(krate, parts, outermost);
    let file = made.to_bytes();
    let read = Interface::from_bytes(file.clone()).expect("it reads back");
    assert!(read.is_same(&made) && read.to_bytes() == file);

    let given = if krate == "core" {
        vec![read]
    } else {
        vec![core(), read]
    };
    let user = accepted("user", &format!("pub fn hatch(egg: &{egg}) {{}}"), &given);
    let module = innermost(krate, parts);
    assert!(user.path_of(id(&module)) == Some(module.as_bytes()));
    paths_through(krate, &file)
}

#[test]
fn only_columns_copy_the_paths_above_a_hidden_module() {
    for krate in ["core", "std", "nest"] {
        let count = |parts: usize| reads_back(krate, parts, "mod", &format!("{krate}::Egg"));
        let at_the_bound = if krate == "nest" { 1 } else { BOUND - 1 };
        assert_eq!(count(BOUND), at_the_bound);
        assert_eq!(count(BOUND + 1), 1);
    }
}

#[test]
fn a_name_is_found_at_the_deepest_path() {
    for krate in ["core", "std", "nest"] {
        for parts in [BOUND, BOUND + 1] {
            let egg = format!("{}::Egg", innermost(krate, parts));
            assert_eq!(reads_back(krate, parts, "pub mod", &egg), parts - 1);
        }
    }
}
