// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What antt derives from a `data` or `record` declaration (s6 §6.7) has the names, types and terms on which other texts rest: `antt print` gives what the file beside the text holds.

mod common;

fn prints(text: &str, printed: &str) {
    let dir = std::env::temp_dir().join(format!("antt-print-derived-{}", common::unique()));
    std::fs::create_dir_all(&dir).expect("a folder");
    std::fs::write(
        dir.join("antt-project.json"),
        r#"{"name": "s", "src": "."}"#,
    )
    .expect("written");
    std::fs::write(dir.join("Lib.antt"), text).expect("written");
    let out = std::process::Command::new(common::antt_program())
        .args(["print", "--no-cache", "Lib.antt"])
        .current_dir(&dir)
        .output()
        .expect("antt runs");
    std::fs::remove_dir_all(&dir).expect("removed");
    let said = String::from_utf8_lossy(&out.stdout);
    let differs = said.lines().zip(printed.lines()).find(|(a, b)| a != b);
    assert_eq!(differs, None, "printed, and wanted");
    assert_eq!(
        said.len(),
        printed.len(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn of_plain_types_families_and_records() {
    prints(
        include_str!("data/derived_plain.txt"),
        include_str!("data/derived_plain.printed.txt"),
    );
}

#[test]
fn of_blocks_and_dependent_fields() {
    prints(
        include_str!("data/derived_blocks.txt"),
        include_str!("data/derived_blocks.printed.txt"),
    );
}
