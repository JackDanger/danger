// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::SourceFile;

/// It formats the result again too.
fn assert_layout(text: &str, expected: &str) {
    for given in [text, expected] {
        let source = SourceFile::new(String::from(given)).expect("it is small");
        assert_eq!(
            format::format(&source).expect("it formats").as_str(),
            expected
        );
    }
}

#[test]
fn keeps_members_together() {
    let together = "const A: u8 = 1;\nconst B: u8 = 2;\n\nstatic C: u8 = 3;\n";
    assert_layout(together, together);
    assert_layout(
        "trait T{type A;fn f();fn g(){}fn h();}",
        "trait T {\n    type A;\n    fn f();\n\n    fn g() {}\n\n    fn h();\n}\n",
    );
}

#[test]
fn packs_long_literals() {
    let row =
        "    0x1234_5678_9abc_def0, 0x1234_5678_9abc_def0, -0x1234_5678_9abc_def0, '\\u{10ffff}',\n";
    let table = format!("const T: U = [\n{row}{row}];\n");
    assert_layout(&table, &table);
}

#[test]
fn skips_a_marked_item() {
    assert_layout(
        "#[rattlefmt::skip]\nconst A :u8=1 ;\nconst B :u8=2 ;",
        "#[rattlefmt::skip]\nconst A :u8=1 ;\n\nconst B: u8 = 2;\n",
    );
}
