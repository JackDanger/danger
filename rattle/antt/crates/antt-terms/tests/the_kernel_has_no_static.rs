// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The kernel keeps no global state: outside what is compiled for tests alone, it declares no `static`.

use std::fs;
use std::path::Path;

const FOR_TESTS: [&str; 2] = ["#[cfg(test)]", "#[cfg(any(test, antt_plain_way))]"];

/// The numbers of the lines that declare a `static`. An item under an attribute of [`FOR_TESTS`] is passed over; rustfmt's layout tells where it ends.
fn statics(text: &str) -> Vec<usize> {
    let mut passing_over = None;
    let mut found = Vec::new();
    for (n, line) in text.lines().enumerate() {
        let code = line.split("//").next().unwrap_or("").trim_end();
        let indent = code.len() - code.trim_start().len();
        match passing_over {
            Some(at) if indent == at && code.ends_with(['}', ';', ',']) => passing_over = None,
            Some(at) if indent < at && !code.is_empty() => passing_over = None,
            Some(_) => {}
            None if FOR_TESTS.contains(&code.trim_start()) => passing_over = Some(indent),
            None => {
                let begins_a_word = |at: usize| {
                    !code[..at].ends_with(|c: char| c == '\'' || c == '_' || c.is_alphanumeric())
                };
                if code.match_indices("static ").any(|it| begins_a_word(it.0)) {
                    found.push(n + 1);
                }
            }
        }
    }
    found
}

fn look_below(folder: &Path, found: &mut Vec<String>) {
    for entry in fs::read_dir(folder).expect("a folder of the kernel's sources") {
        let path = entry.expect("an entry of that folder").path();
        if path.file_stem().is_some_and(|it| it == "tests") {
            continue;
        }
        if path.is_dir() {
            look_below(&path, found);
        } else if path.extension().is_some_and(|it| it == "rs") {
            let text = fs::read_to_string(&path).expect("a source file");
            let lines = statics(&text).into_iter();
            found.extend(lines.map(|n| format!("{}:{n}", path.display())));
        }
    }
}

#[test]
fn no_source_declares_a_static() {
    let mut found = Vec::new();
    look_below(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("src"),
        &mut found,
    );
    assert!(
        found.is_empty(),
        "the kernel keeps no global state, and these lines declare a `static`: {found:?}. Pass the state as an argument."
    );
}

#[test]
fn a_static_is_seen_wherever_it_stands() {
    let text = "static A: u8 = 0;
fn f(s: &'static str) {
    static mut B: u8 = 0; // static C
    #[cfg(test)]
    g();
    thread_local! { static D: u8 = 0; }
    #[cfg(test)]
    h()
}
#[cfg(test)]
thread_local! {
    static E: u8 = 0;
}
pub(crate) static F: u8 = 0;
";
    assert_eq!(statics(text), [1, 3, 6, 14]);
}
