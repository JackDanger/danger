// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words of an author's files that could name something generated, like `fs-read-needs`.

use antt::File;
use std::collections::BTreeSet;

#[derive(Drop)]
pub struct Words {
    seen: BTreeSet<String>,
    /// What comes before each `-` of a word.
    starts: BTreeSet<String>,
    /// The words without their brackets.
    names: BTreeSet<String>,
}

impl Words {
    #[never_panics]
    pub fn none() -> Self {
        Words {
            seen: BTreeSet::new(),
            starts: BTreeSet::new(),
            names: BTreeSet::new(),
        }
    }

    #[never_panics]
    pub fn add(&mut self, files: &[File]) {
        for file in files {
            for word in file.text().split(|c: char| " \t\r\n.,;(){}«»".contains(c)) {
                if word.contains('-') && self.seen.insert(String::from(word)) {
                    self.add_parts(word);
                }
            }
        }
    }

    #[never_panics]
    fn add_parts(&mut self, word: &str) {
        let mut rest = word;
        while let Some((start, _)) = rest.rsplit_once('-') {
            self.starts.insert(String::from(start));
            rest = start;
        }
        for part in word.split(|c: char| "[]⦃⦄@".contains(c)) {
            self.names.insert(String::from(part));
        }
    }

    /// Whether one names what is generated or written for this item.
    #[never_panics]
    pub fn are_about(&self, item: &str) -> bool {
        self.starts.contains(&String::from(item))
    }

    #[never_panics]
    pub fn have(&self, name: &str) -> bool {
        self.names.contains(&String::from(name))
    }
}
