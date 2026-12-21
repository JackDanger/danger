// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A module's file may lie in the folder of its children.

mod common;

use std::process::Command;

#[test]
fn a_module_has_its_file_beside_its_folder_or_in_it() {
    let dir = std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("antt-lib-files-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let write = |file: &str, text: &str| {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    };
    let check = |what: &str| {
        let out = Command::new(common::antt_program())
            .current_dir(&dir)
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .args(["check", what])
            .output()
            .expect("antt runs");
        let said = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
        (out.status.success(), said.contains("it has two files"))
    };
    write("antt-project.json", r#"{"name": "l"}"#);
    write("src/Lib.antt", "pub mod A\n");
    write("src/A/Lib.antt", "pub mod B\n");
    write("src/A/B.antt", "abbrev pub t : Type 1\nt = Type 0\n");
    for what in [".", ".", "src/A/Lib.antt", "src/A/B.antt"] {
        assert_eq!(check(what), (true, false), "{what}");
    }
    write("src/A.antt", "pub mod B\n");
    for what in [".", "src/A/Lib.antt", "src/A.antt", "src/Lib.antt"] {
        assert_eq!(check(what), (false, true), "{what}");
    }
    std::fs::remove_file(dir.join("src/A/Lib.antt")).expect("removed");
    assert_eq!(check("."), (true, false));
    let _ = std::fs::remove_dir_all(&dir);
}
