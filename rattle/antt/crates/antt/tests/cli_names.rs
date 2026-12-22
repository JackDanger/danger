// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the command prints about a core file or an artifact whose names hold what no line may hold
//! (docs/listing.md, "Names"): a name ends no line and no field, and what is printed reads back.

mod common;

use std::path::PathBuf;
use std::process::{Command, Output};

/// A directory of this test's own, with the file `F.core.antt` in it.
fn with_file(test: &str, text: &str) -> PathBuf {
    let dir = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-cli-names-{test}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a directory");
    common::write(dir.join("F.core.antt"), text).expect("a file");
    dir
}

fn antt(dir: &PathBuf, args: &[&str]) -> Output {
    let mut c = Command::new(common::antt_program());
    c.current_dir(dir).args(args).output().expect("antt runs")
}

/// `odd` is a line end, a forged row of `--timings`, a tab and a forged verdict; `uses` reads it.
const TEXT: &str = "\"a\\u{a}evil\\u{9}def\\u{9}1\\u{9}1\\u{9}0\\u{9}0\\u{9}\\u{9}\\u{9}0\\u{9}\\u{a}rejected [Parse]\" : Type 1
\"a\\u{a}evil\\u{9}def\\u{9}1\\u{9}1\\u{9}0\\u{9}0\\u{9}\\u{9}\\u{9}0\\u{9}\\u{a}rejected [Parse]\" = Type 0

uses : Type 1
uses = \"a\\u{a}evil\\u{9}def\\u{9}1\\u{9}1\\u{9}0\\u{9}0\\u{9}\\u{9}\\u{9}0\\u{9}\\u{a}rejected [Parse]\"
";

#[test]
fn a_row_of_timings_is_one_line_of_ten_fields() {
    let dir = with_file("timings", TEXT);
    let out = antt(&dir, &["check", "--timings", "F.core.antt"]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let rows = String::from_utf8(out.stdout).expect("text");
    // (the header, and a row for each of the two definitions)
    assert_eq!(rows.lines().count(), 3, "{rows}");
    assert!(
        rows.lines().all(|row| row.split('\t').count() == 10),
        "{rows}"
    );
    let stated = "a\\u{a}evil\\u{9}def";
    assert!(
        rows.lines()
            .nth(1)
            .is_some_and(|row| row.starts_with(stated)),
        "{rows}"
    );
    // (and where `uses`' row lists what it read)
    assert!(
        rows.lines().nth(2).is_some_and(|row| row.contains(stated)),
        "{rows}"
    );
}

#[test]
fn what_is_printed_checks_as_the_same_number_of_definitions() {
    let dir = with_file("print", TEXT);
    let printed = antt(&dir, &["print", "F.core.antt"]);
    assert_eq!(printed.status.code(), Some(0), "{printed:?}");
    common::write(dir.join("G.core.antt"), &printed.stdout).expect("a file");
    let said = |file: &str| {
        let out = antt(&dir, &["check", file]);
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        let (out, err) = (
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        format!("{out}{err}").replace(file, "FILE")
    };
    assert!(
        said("F.core.antt").contains("2 definition"),
        "{}",
        said("F.core.antt")
    );
    assert_eq!(said("F.core.antt"), said("G.core.antt"));
}

#[test]
fn a_name_from_the_command_line_ends_no_line() {
    let dir = with_file("echo", TEXT);
    for command in ["nf", "type"] {
        let out = antt(&dir, &[command, "F.core.antt", "no\nrejected [Parse]"]);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        let said = String::from_utf8_lossy(&out.stderr);
        assert_eq!(said.lines().count(), 1, "{said}");
        assert!(said.contains("`no\\u{a}rejected [Parse]`"), "{said}");
    }
}
