// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The source of three crates.

use crate::paths::{pieces, rename};
use files::{Disk, Files, Memory};
use std::collections::HashSet;

#[derive(Clone, Drop)]
pub struct Program {
    /// The last depends on the others.
    pub crates: Vec<String>,
    /// Each path, with its text.
    files: Vec<(String, String)>,
}

impl Program {
    pub fn read(folder: &str, top: &str) -> Program {
        let crates = vec![
            String::from("low"),
            String::from("side"),
            String::from("app"),
        ];
        let files = vec![
            (file_of("low"), read(folder, "low")),
            (file_of("side"), read(folder, "side")),
            (file_of("app"), read(folder, top)),
            (file_of("outer"), read(folder, "outer")),
        ];
        Program { crates, files }
    }

    pub fn files(&self) -> Memory {
        let mut files = Memory::new();
        for (path, text) in &self.files {
            files.insert(path.as_str(), text.clone().into_bytes());
        }
        files
    }

    /// Those on its `// id:` lines.
    pub fn listed_paths(&self) -> Vec<String> {
        let mut paths = Vec::new();
        for (_, text) in &self.files {
            for line in text.lines() {
                if let Some(path) = line.strip_prefix("// id: ") {
                    paths.push(String::from(path));
                }
            }
        }
        paths
    }

    /// The words of its code.
    pub fn words(&self) -> HashSet<String> {
        let mut words = HashSet::new();
        for (_, text) in &self.files {
            for line in text.lines() {
                for piece in pieces(line) {
                    if !line.starts_with("//") && piece.chars().any(|it| it.is_ascii_alphabetic()) {
                        words.insert(piece);
                    }
                }
            }
        }
        words
    }

    pub fn renamed(&self, old: &str, new: &str) -> Program {
        let (mut crates, mut files) = (Vec::new(), Vec::new());
        for name in &self.crates {
            crates.push(rename(name, old, new));
        }
        for (path, text) in &self.files {
            files.push((rename(path, old, new), rename(text, old, new)));
        }
        Program { crates, files }
    }
}

/// Takes the name of a crate or a module.
pub fn file_of(name: &str) -> String {
    format!("./{name}.rt")
}

fn read(folder: &str, name: &str) -> String {
    let bytes = Disk
        .read(&format!("{folder}/{name}.rt"))
        .expect("the file is readable");
    String::from_utf8(bytes).ok().expect("the file is text")
}
