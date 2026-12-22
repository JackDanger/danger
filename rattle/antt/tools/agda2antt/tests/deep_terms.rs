// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value written out in constructors is nested as deep as it is long, and the converter recurses
//! as deep as a term is nested. This runs the built program, since the room is made in `main`.

use std::process::Command;

/// 'big = suc (suc … zero)', twenty thousand deep: on the main thread's 8 MiB the program ended with
/// "has overflowed its stack".
#[test]
fn a_numeral_twenty_thousand_deep_is_emitted() {
    const DEPTH: usize = 20_000;
    let dir = std::env::temp_dir().join(format!("agda2antt-deep-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("deep.agda-lib"), "name: deep\ninclude: .\n").unwrap();
    // (the converter finds a name's module by that module's source file)
    std::fs::write(dir.join("Deep.agda"), "").unwrap();
    // (and the antt library's name in the project file beside the output folder)
    let project = r#"{"name": "deep"}"#;
    std::fs::write(dir.join("antt-project.json"), project).unwrap();
    let (nat, zero, suc) = (
        r#"["Deep.ℕ" 2 1]"#,
        r#"["Deep.ℕ.zero" 4 1]"#,
        r#"["Deep.ℕ.suc" 6 1]"#,
    );
    let big = format!(
        "{}(con {zero}){}",
        format!("(con {suc} (arg vrw ").repeat(DEPTH),
        "))".repeat(DEPTH)
    );
    let dump = format!(
        "(begin)\n\
         (entry {nat} (type (sort (slit 0))) (data 0 {zero} {suc}) (fixity non unrelated))\n\
         (entry {zero} (type (def {nat})) (data-cons {nat} w) (fixity non unrelated))\n\
         (entry {suc} (type (pi vrw \"_\" (def {nat}) (def {nat}))) (data-cons {nat} w) (fixity non unrelated))\n\
         (entry [\"Deep.big\" 8 1] (type (def {nat})) (function (clause (tel) (pats) {big})) (fixity non unrelated) (principal -))\n\
         (end 4)\n"
    );
    std::fs::write(dir.join("Deep.dump"), dump).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_agda2antt"))
        .args(["emit", "--agda", "/nonexistent/agda", "--library"])
        .arg(dir.join("deep.agda-lib"))
        .arg("--work")
        .arg(dir.join("work"))
        .arg("--out")
        .arg(dir.join("src"))
        .arg(dir.join("Deep.dump"))
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{:?}\n{stderr}", out.status);
    let text = std::fs::read_to_string(dir.join("src/Deep.antt")).unwrap();
    assert_eq!(
        text.matches("suc").count(),
        DEPTH + 1,
        "one more in the data declaration"
    );
    let _ = std::fs::remove_dir_all(&dir);
}
