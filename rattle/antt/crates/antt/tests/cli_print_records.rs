// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt print X.decls.oantt` lists a record pack (antt-elab's `records`): its header lines as
//! written, then one line per record; a damaged pack is refused with exit 2.

mod common;

use antt_elab::records::{ItemBlob, Pack, Read, ReadKind, Record, RecordKey, ReportJson, Rows};
use std::process::Command;

#[test]
fn antt_print_lists_a_record_pack_and_refuses_a_damaged_one() {
    let dir = std::env::temp_dir().join(format!("antt-print-records-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("Core.Path.decls.oantt");
    let mut pack = Pack::empty("Core.Path", "std");
    pack.put(Record {
        key: RecordKey([7; 32]),
        reads: [Read {
            kind: ReadKind::Body,
            name: "Core.Path.refl".into(),
            hash: antt_text::hash::Digest([1; 32]),
        }]
        .into(),
        items: ItemBlob(b"ATB2\x00".to_vec()),
        rows: Rows(serde_json::json!({"globals": [], "exports": [], "derived": []})),
        report: ReportJson(serde_json::json!({"name": "sym", "status": "admitted"})),
        last_hit: 0,
    });
    pack.save(&path).unwrap();
    let out = Command::new(common::antt_program())
        .arg("print")
        .arg(&path)
        .output()
        .expect("antt runs");
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(text.starts_with("--@ antt-records "), "{text}");
    assert!(text.contains("--@ module Core.Path\n"), "{text}");
    assert!(text.contains("--@ generation 1\n"), "{text}");
    assert!(
        text.lines()
            .any(|l| l.starts_with("record 0707070707070707") && l.ends_with("reads: 1")),
        "{text}"
    );
    assert!(
        text.lines()
            .any(|l| l.starts_with("  body ") && l.contains("Core.Path.refl ")),
        "{text}"
    );
    // one byte flipped: refused, saying why
    let mut bytes = std::fs::read(&path).unwrap();
    let last = bytes.len() - 1;
    bytes[last] ^= 0xff;
    common::write(&path, &bytes).unwrap();
    let out = Command::new(common::antt_program())
        .arg("print")
        .arg(&path)
        .output()
        .expect("antt runs");
    assert_eq!(out.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("digest"),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = std::fs::remove_dir_all(&dir);
}
