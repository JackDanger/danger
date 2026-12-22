// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lists of probes, and what they ask of each function.

#![dialect(Rust)]

use super::elf::Function;
use super::recorder::MAX_ACTIONS;
use crate::format::{self, Field, Kind, Tag};
use std::collections::HashMap;

const ARGUMENT_WORDS: usize = 6;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Source {
    Argument(usize),
    Result,
}

impl Source {
    pub fn after(self, words: usize) -> Source {
        match self {
            Source::Argument(word) => Source::Argument(word + words),
            Source::Result => Source::Result,
        }
    }
}

/// An event that a function records at each call.
#[derive(Clone, Copy)]
pub struct Action {
    pub kind: Kind,
    pub tag: u16,
    pub source: Source,
}

struct Probe {
    kind: Kind,
    pattern: String,
    source: Source,
    /// Empty if each function goes by its own name.
    name: String,
    /// Whether it is from the user's lists, and has yet to match a function.
    is_unused: bool,
}

pub struct Probes {
    probes: Vec<Probe>,
    tags: Vec<Tag>,
    numbers: HashMap<(u8, String), u16>,
}

impl Probes {
    /// Those that every trace has.
    pub fn new() -> Result<Self, String> {
        let mut all = Probes {
            probes: Vec::new(),
            tags: format::first_tags(),
            numbers: HashMap::new(),
        };
        all.add_list(include_str!("always.txt"))?;
        for index in 0..all.probes.len() {
            all.probes[index].is_unused = false;
        }
        Ok(all)
    }

    pub fn add_list(&mut self, list: &str) -> Result<(), String> {
        for line in list.lines() {
            if !line.trim().is_empty() && !line.starts_with('#') {
                self.probes.push(parse(line).map_err(
                    |reason| format!("this probe {reason}: {line}"),
                )?);
            }
        }
        Ok(())
    }

    /// A function has at most one zone, by the first line that gives it one.
    pub fn actions_of(&mut self, function: &Function) -> Result<Vec<Action>, String> {
        let (mut actions, mut has_zone) = (Vec::new(), false);
        for index in 0..self.probes.len() {
            let probe = &self.probes[index];
            let (kind, source) = (probe.kind, probe.source);
            if !names(&probe.pattern, function) || has_zone && kind.spans_call() {
                continue;
            }

            let name = if probe.name.is_empty() {
                function.name.clone()
            } else {
                probe.name.clone()
            };
            let action = Action {
                kind,
                tag: self.number(kind, name)?,
                source,
            };
            actions.insert(if kind.spans_call() { 0 } else { actions.len() }, action);
            has_zone |= kind.spans_call();
            self.probes[index].is_unused = false;
        }

        if actions.len() > MAX_ACTIONS {
            return Err(format!("{} has over {MAX_ACTIONS} probes", function.name));
        }
        if !has_zone && actions.iter().any(|it| it.source == Source::Result) {
            return Err(format!("{} needs a zone, for its result to be read", function.name));
        }
        Ok(actions)
    }

    fn number(&mut self, kind: Kind, name: String) -> Result<u16, String> {
        let key = (kind as u8, name.clone());
        if let Some(number) = self.numbers.get(&key) {
            return Ok(*number);
        }
        self.tags.push(Tag { kind, name });
        let number = u16::try_from(self.tags.len()).map_err(|_| String::from(
            "the probes have too many names",
        ))?;
        self.numbers.insert(key, number);
        Ok(number)
    }

    pub fn header(&self) -> Vec<u8> {
        format::write_header(&self.tags)
    }

    pub fn note_unused(&self, notes: &mut Vec<String>) {
        for probe in &self.probes {
            if probe.is_unused {
                notes.push(format!("no function is left for {}", probe.pattern));
            }
        }
    }
}

/// Reads `KIND PATTERN [WORD] [as NAME]`.
fn parse(line: &str) -> Result<Probe, &'static str> {
    let (start, name) = line.split_once(" as ").unwrap_or((line, ""));
    let mut words = start.split_whitespace();
    let kind = match Kind::named(words.next().unwrap_or("")) {
        None | Some(Kind::Return | Kind::Usage) => return Err("has an unknown kind"),
        Some(kind) => kind,
    };
    let pattern = words.next().ok_or("has no pattern")?.to_string();

    let mut source = Source::Argument(0);
    if kind.words() > 0 {
        source = parse_source(kind, words.next().unwrap_or("")).ok_or(
            "names no word that its kind can read",
        )?;
    }
    if words.next().is_some() {
        return Err("has more than its kind takes");
    }
    Ok(Probe {
        kind,
        pattern,
        source,
        name: name.trim().to_string(),
        is_unused: true,
    })
}

fn parse_source(kind: Kind, text: &str) -> Option<Source> {
    if text == "result" && kind.fields().0 == Field::Word && kind.words() == 1 {
        return Some(Source::Result);
    }
    let word = text.parse::<usize>().ok()?;
    if word <= ARGUMENT_WORDS - kind.words() {
        Some(Source::Argument(word))
    } else {
        None
    }
}

/// A star skips the runtime's other routines, which have conventions of their own.
fn names(pattern: &str, function: &Function) -> bool {
    let name = function.name.as_str();
    match pattern.split_once('*') {
        None => pattern == name,
        Some(("_", rest)) => function.is_system_call() && ends_as(&name[1..], rest),
        Some((start, rest)) => function.is_ordinary()
            && name.starts_with(start)
            && ends_as(&name[start.len()..], rest),
    }
}

/// Whether a text matches a star, and then this pattern.
fn ends_as(text: &str, pattern: &str) -> bool {
    let (mut text, mut pattern) = (text, pattern);
    while let Some((piece, rest)) = pattern.split_once('*') {
        let Some(at) = text.find(piece) else {
            return false;
        };
        text = &text[at + piece.len()..];
        pattern = rest;
    }
    text.ends_with(pattern)
}
