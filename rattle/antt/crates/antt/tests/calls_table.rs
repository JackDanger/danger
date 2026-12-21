// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `fixtures/calls`: texts at the spot where a recursive call is matched to its induction hypothesis (
//! matches §11.8). `fixtures/calls/README.md` says where they come from. `TABLE.tsv` gives for each what a right antt says and what
//! antt said in a recorded run. The two differ where antt was at fault, so these are no fixtures of the accept and reject
//! gates. What is held here: antt says the one or the other, so that nothing gets worse unseen and a cure needs no edit.
//!
//! The second test runs the nets of `fixtures/calls/nets`. The third makes a twin of every accept fixture that has a recursive call (`tools/call-twins/twins.py`, mode U):
//! a blank of a recursive call has its value at the call, so the fixtures as written do not open one. The twins do.
#![cfg(target_os = "linux")] // (the tool bounds its own memory by a call that Linux has)

mod common;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

fn antt_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// antt run on `text`, alone in a project of its own under `dir`, with its axioms accepted: its exit status, all that it printed, and whether the text has a hole.
fn run(dir: &Path, text: &str) -> (Option<i32>, String, bool) {
    let _ = std::fs::remove_dir_all(dir);
    std::fs::create_dir_all(dir).expect("a folder");
    common::scratch_project(dir);
    let file = dir.join("Text.antt");
    common::write(&file, text).expect("written");
    let code = (text.lines()).filter(|l| !l.trim_start().starts_with("--"));
    let holes = code.clone().any(|l| l.contains('?') || l.contains("{!"));
    let mut args = vec!["check", "--no-cache"];
    if holes {
        args.push("--allow-holes");
    }
    let antt = |more: &[&str]| {
        let out = Command::new(common::antt_program())
            .args(&args)
            .args(more)
            .arg(&file)
            .output()
            .expect("antt runs");
        let said = [out.stdout, out.stderr].map(|s| String::from_utf8_lossy(&s).into_owned());
        (out.status.code(), said.concat())
    };
    let first = antt(&[]);
    let axioms: Vec<&str> = (first.1.lines())
        .filter_map(|l| Some(l.split_once(".antt: axiom: ")?.1))
        .collect();
    let (code, said) = match axioms.is_empty() {
        true => first.clone(),
        false => antt(&["--allow-axioms", &axioms.join(",")]),
    };
    let _ = std::fs::remove_dir_all(dir);
    (code, said, holes)
}

/// What antt says of `text` ([`run`]): `accept`, `accept-with-holes`, `reject KIND` (the first refusal's), or `fault` (exit status 3, or any
/// other); and ` panic` after it where antt admitted the text and a panic was printed on the way.
fn verdict(dir: &Path, text: &str) -> String {
    let (code, said, holes) = run(dir, text);
    match code {
        Some(0) => {
            let panic = if said.contains("panicked at") {
                " panic"
            } else {
                ""
            };
            format!("accept{}{panic}", if holes { "-with-holes" } else { "" })
        }
        // (`FILE:LINE:COLUMN: KIND: …`, or `… unsolved ?0 …`)
        Some(1) => (said.lines())
            .filter_map(|l| l.split_once(".antt:")?.1.splitn(3, ':').nth(2))
            .filter_map(|rest| rest.split_whitespace().next())
            .map(|kind| format!("reject {}", kind.trim_end_matches(':')))
            .next()
            .unwrap_or_else(|| format!("reject, and no kind was read in: {said}")),
        _ => "fault".to_string(),
    }
}

fn scratch(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!("antt-calls-{tag}-{}", std::process::id()))
}

/// The rows of a table whose lines are fields parted by tabs; a line that begins with `#` is a comment.
fn rows(file: &Path) -> Vec<Vec<String>> {
    let text = std::fs::read_to_string(file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    (text.lines())
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .map(|l| l.split('\t').map(str::to_string).collect())
        .collect()
}

#[test]
fn each_text_is_judged_as_a_right_antt_would_or_as_trunk_did() {
    let folder = antt_root().join("fixtures/calls");
    let table = rows(&folder.join("TABLE.tsv"));
    let listed: BTreeSet<String> = table.iter().map(|r| format!("{}.antt", r[0])).collect();
    let there: BTreeSet<String> = (std::fs::read_dir(&folder).expect("the folder"))
        .map(|e| {
            e.expect("an entry")
                .file_name()
                .to_string_lossy()
                .into_owned()
        })
        .filter(|n| n.ends_with(".antt"))
        .collect();
    assert_eq!(
        listed, there,
        "TABLE.tsv has a row for each text of fixtures/calls, and for nothing else"
    );
    let mut wrong = Vec::new();
    for row in &table {
        let [name, right, trunk] = &row[..] else {
            panic!("a row of TABLE.tsv has three fields: {row:?}")
        };
        let text = std::fs::read_to_string(folder.join(format!("{name}.antt"))).expect("a text");
        let says = verdict(&scratch("table"), &text);
        if says != *right && says != *trunk {
            wrong.push(format!(
                "{name}: antt says `{says}`; right is `{right}`; trunk said `{trunk}`"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// `fixtures/calls/nets`: many small texts to a file, each written against one kind of call. A line `@@@@ NAME<tab>VERDICT` begins a text; a line that begins
/// with `#` before the first of them is a comment. antt says of each what its line says.
#[test]
fn the_nets_are_judged_as_their_lines_say() {
    let folder = antt_root().join("fixtures/calls/nets");
    let mut files: Vec<PathBuf> = (std::fs::read_dir(&folder).expect("the folder"))
        .map(|e| e.expect("an entry").path())
        .collect();
    files.sort();
    let (mut texts, mut wrong) = (0, Vec::new());
    for file in &files {
        let all = std::fs::read_to_string(file).expect("a net");
        for entry in all.split("\n@@@@ ").skip(1) {
            let (line, text) = entry.split_once('\n').expect("a text after its line");
            let (name, verdict_wanted) = line.split_once('\t').expect("a name, a tab, a verdict");
            let says = verdict(&scratch("nets"), text);
            texts += 1;
            if says != verdict_wanted {
                wrong.push(format!(
                    "{}: {name}: antt says `{says}`; its line says `{verdict_wanted}`",
                    file.display()
                ));
            }
        }
    }
    assert!(
        texts >= 108,
        "only {texts} texts were read: has the nets' form moved?"
    );
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Every accept fixture with a recursive call in a one-line clause, with an `unfold … in` at the head of each such clause, so that nothing
/// is carried from the reading of the clause as written. Such a twin is a right text. antt admits it, but for those that
/// `fixtures/calls/TWINS-REFUSED.tsv` lists with the kind of their refusal: fixtures of what is carried, above all. None ends in a fault or a panic.
#[test]
fn the_accept_fixtures_are_admitted_where_nothing_is_carried() {
    let out = scratch("twins");
    let _ = std::fs::remove_dir_all(&out);
    let made = Command::new(common::python3())
        .arg(antt_root().join("tools/call-twins/twins.py"))
        .arg(&out)
        .arg(antt_root().join("fixtures/surface/accept"))
        .env("MODES", "U")
        .output()
        .expect("python3 runs");
    assert!(
        made.status.success(),
        "{}",
        String::from_utf8_lossy(&made.stderr)
    );
    let twins: Vec<String> = (rows(&out.join("MANIFEST.tsv")).into_iter())
        .map(|r| r[0].clone())
        .collect();
    assert!(
        twins.len() >= 300,
        "the tool made {} twins: has the fixtures' form moved?",
        twins.len()
    );
    let refused: BTreeMap<String, String> =
        (rows(&antt_root().join("fixtures/calls/TWINS-REFUSED.tsv")).into_iter())
            .map(|r| (r[0].clone(), r[1].clone()))
            .collect();
    let workers = 8;
    let wrong: Vec<String> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..workers)
            .map(|w| {
                let (twins, refused, out) = (&twins, &refused, &out);
                s.spawn(move || {
                    let mut wrong = Vec::new();
                    for twin in twins.iter().skip(w).step_by(workers) {
                        let text = std::fs::read_to_string(out.join(twin)).expect("a twin");
                        let says = verdict(&scratch(&format!("twin-{w}")), &text);
                        let listed = refused.get(twin).map(String::as_str);
                        if says != "accept" && Some(says.as_str()) != listed {
                            wrong.push(format!("{twin}: antt says `{says}`; listed: {listed:?}"));
                        }
                    }
                    wrong
                })
            })
            .collect();
        (handles.into_iter())
            .flat_map(|h| h.join().expect("a worker"))
            .collect()
    });
    let _ = std::fs::remove_dir_all(&out);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
