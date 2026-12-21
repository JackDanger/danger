// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A reader that links `antt-formats` and no elaborator takes a checked file apart, and writes the same bytes again.

mod common;

use antt_formats::envelope::sealed;
use antt_formats::head::{OwnLines, Stated};
use antt_formats::rows::Interface;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

#[derive(Default)]
struct Unread(BTreeMap<String, String>);

impl OwnLines for Unread {
    fn take(&mut self, key: &str, _: &str, line: &str) -> Result<(), String> {
        *self.0.entry(key.into()).or_default() += &format!("{line}\n");
        Ok(())
    }

    fn lacks(&self) -> Option<&'static str> {
        None
    }
}

#[test]
fn each_file_of_the_libraries_and_of_the_fixtures_comes_back() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let cache = std::env::temp_dir().join(format!("antt-formats-{}", common::unique()));
    for folder in ["lib", "fixtures/surface/accept", "fixtures/surface/report"] {
        let mut antt = std::process::Command::new(common::antt_program());
        antt.env("ANTT_CACHE_DIR", &cache);
        (antt.args(["check", "--allow-holes"]).arg(root.join(folder)))
            .output()
            .expect("it runs");
    }
    let (mut files, mut keys) = (0, BTreeSet::new());
    for file in std::fs::read_dir(&cache).expect("a cache") {
        let file = file.expect("a file").path();
        let Ok(bytes) = std::fs::read(&file) else {
            continue;
        };
        let mut unread = Unread::default();
        let read = Stated::default().parsed_on(None, &bytes, 0, (false, true), &mut unread);
        let Some(mut stated) = read.ok().filter(|it| !it.source_only) else {
            continue;
        };
        assert!(Stated::parse(&bytes).is_ok(), "{file:?}");
        let object = stated.interface_once().expect("an interface");
        let rows = object["globals"].as_array().expect("rows").iter();
        keys.extend(rows.flat_map(|it| it.as_object().expect("a row").keys().cloned()));
        keys.extend(object.as_object().expect("an object").keys().cloned());
        let again = Interface::of_json(&object).expect("it is read").json();
        stated.interface_line = Some(again.to_string().as_bytes().into());
        let lines = stated.lines(&|key| unread.0.get(key).cloned().unwrap_or_default());
        assert!(
            sealed(&lines, &bytes[stated.body_start..]) == bytes,
            "{file:?}"
        );
        files += 1;
    }
    std::fs::remove_dir_all(&cache).expect("it goes");
    assert!(files > 500, "{files} files");
    for key in ["at-least", "beside-a-child", "instance", "lends"] {
        assert!(keys.contains(key), "no file has `{key}`: {keys:?}");
    }
}
