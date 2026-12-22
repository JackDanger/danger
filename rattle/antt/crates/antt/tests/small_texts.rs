// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small texts, a rule or a corner each, in `tests/small_texts/`. A file holds several projects: a line `=== PATH` begins a file of one. The comment above a declaration
//! says what `antt report --allow-holes` answers: its status, and of a refusal the kind and perhaps the code. A declaration with no comment is admitted.

mod common;

use serde_json::Value;
use std::path::Path;
use std::process::Command;

macro_rules! packs {
    ($($name:ident)*) => {
        $(#[test]
        fn $name() {
            let pack = include_str!(concat!("small_texts/", stringify!($name), ".txt"));
            holds_its_marks(stringify!($name), pack);
        })*
    };
}

packs! { blanks congruence declarations found goals grind_found grind_more levels matches mended mixed names_and_calls tactics terms walked walked_further wider wider_still }

fn holds_its_marks(name: &str, pack: &str) {
    let dir = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
        .join(format!("antt-small-texts-{name}-{}", common::unique()));
    let files = (pack.split("=== ").skip(1)).map(|it| it.split_once('\n').expect("a path"));
    for (path, text) in files.clone() {
        let path = dir.join(path);
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("a folder");
        std::fs::write(path, text).expect("a file");
    }
    let texts = files.filter(|it| it.0.ends_with(".antt"));
    let differ = Vec::from_iter(texts.flat_map(|(path, text)| differences(&dir, path, text)));
    std::fs::remove_dir_all(&dir).expect("the folder goes");
    assert!(differ.is_empty(), "in {name}.txt:\n{}", differ.join("\n"));
}

fn differences(dir: &Path, path: &str, text: &str) -> Vec<String> {
    let out = Command::new(common::antt_program())
        .args(["report", "--allow-holes"])
        .arg(dir.join(path))
        .env("ANTT_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("antt runs");
    let Ok(report) = serde_json::from_slice::<Value>(&out.stdout) else {
        let said = String::from_utf8_lossy(&out.stderr);
        return vec![format!("{path}: no report: {said}")];
    };
    let caught = report["caught"].as_array().expect("a list");
    let mut differ = Vec::from_iter(caught.iter().map(|it| format!("{path}: caught {it}")));
    let stopped = Some(&report["stopped"]).filter(|it| !it.is_null());
    differ.extend(stopped.map(|it| format!("{path}: stopped: {}", it["message"])));
    let lines = Vec::from_iter(text.lines().map(str::trim));
    let mut met = vec![false; lines.len()];
    for d in report["declarations"].as_array().expect("a list") {
        let name = d["name"].as_str().expect("a name");
        let Some(line) = d["span"]["start"][0].as_u64().map(|it| it as usize - 1) else {
            continue;
        };
        // (of several on one line, the first is the one that is written there)
        if name.contains('@') || std::mem::replace(&mut met[line], true) {
            continue;
        }
        let above = line
            .checked_sub(1)
            .and_then(|it| lines[it].strip_prefix("-- "));
        let (mark, no) = (above.unwrap_or("admitted"), &d["errors"][0]);
        let words = [&d["status"], &no["kind"], &no["matter"]["code"]];
        let got = Vec::from_iter(words.into_iter().filter_map(Value::as_str));
        let marked = Vec::from_iter(mark.split(' '));
        if !got.starts_with(&marked) || marked.len() < got.len().min(2) {
            let (got, summary) = (got.join(" "), &no["summary"]);
            differ.push(format!("{path} {name}: {mark} => {got} {summary}"));
        }
    }
    let unmet = (1..lines.len()).filter(|&it| lines[it - 1].starts_with("-- ") && !met[it]);
    differ.extend(unmet.map(|it| format!("{path}: no report of `{}`", lines[it])));
    differ
}
