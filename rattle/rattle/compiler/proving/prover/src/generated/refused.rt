// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function that the generator refuses has no goals, so antt also reports each mention of them in `proofs/`.
//! This leaves out those reports, where the refusal is reported too.

use crate::Error;
use antt::{File, Location};
use std::collections::BTreeMap;

#[derive(Drop)]
pub struct Refused {
    /// Each one's name, and where it starts.
    functions: Vec<(String, Location)>,
    /// Each file of `proofs/`, by its number.
    texts: BTreeMap<u32, String>,
}

impl Refused {
    pub fn new(proofs: &[File]) -> Self {
        let mut refused = Refused {
            functions: Vec::new(),
            texts: BTreeMap::new(),
        };
        refused.add_files(proofs);
        refused
    }

    pub fn add_files(&mut self, files: &[File]) {
        for file in files {
            self.texts
                .insert(file.location().file(), String::from(file.text()));
        }
    }

    pub fn add(&mut self, function: &str, start: Location) {
        self.functions.push((String::from(function), start));
    }

    pub fn without_mentions(&self, errors: Vec<Error>) -> Vec<Error> {
        let (reported, mut kept) = (self.reported_in(&errors), Vec::new());
        for error in errors {
            if !matches!(self.name_at(&error), Some(name) if is_of_any(name, &reported)) {
                kept.push(error);
            }
        }
        kept
    }

    /// antt reports that a refused function's proof by hand is missing, unless the check leaves it out.
    fn reported_in(&self, errors: &[Error]) -> Vec<&str> {
        let mut reported = Vec::new();
        for (name, start) in &self.functions {
            if errors.iter().any(|error| is_missing_at(error, *start)) {
                reported.push(name.as_str());
            }
        }
        reported
    }

    /// The last part of the path that an error in `proofs/` points at.
    fn name_at(&self, error: &Error) -> Option<&str> {
        let Error::Antt(antt::Error::Rejected { location, .. }) = error else {
            return None;
        };
        let (start, len) = (
            location.span().start() as usize,
            location.span().len() as usize,
        );
        let path = self
            .texts
            .get(&location.file())?
            .as_str()
            .get(start..start.checked_add(len)?)?;
        match path.rsplit_once('.') {
            Some((_, last)) => Some(last),
            None => Some(path),
        }
    }
}

fn is_missing_at(error: &Error, start: Location) -> bool {
    let Error::Antt(antt::Error::Undefined { location, .. }) = error else {
        return false;
    };
    location.file() == start.file() && location.span().start() == start.span().start()
}

/// Whether it is `f-given`, `f-needs` or `f-GOAL-goal`, for one of these functions.
fn is_of_any(name: &str, functions: &[&str]) -> bool {
    for function in functions {
        if let Some(rest) = name.strip_prefix(*function)
            && (rest == "-given"
                || rest == "-needs"
                || rest.starts_with('-') && rest.ends_with("-goal"))
        {
            return true;
        }
    }
    false
}
