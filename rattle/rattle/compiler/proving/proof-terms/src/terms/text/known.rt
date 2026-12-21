// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a goal knows, as text. Each way into a join gets lines of its own, and nothing long is said twice.

use crate::builder::Builder;
use crate::certificate::known::Entry;
use crate::flow::ways::BRANCH;
use crate::terms::expr::{Binder, Braces, Expr, Exprs, Node};
use crate::walks::Pending;
use limits::MAX_PRINTED_DEPTH;
use std::collections::HashSet;

/// What one function's text has so far.
#[derive(Drop)]
pub(crate) struct Printed<'a> {
    /// What its last goal knows.
    entries: Vec<Entry<'a>>,
    /// The names of the types' facts, by their numbers.
    facts: HashSet<u32>,
}

impl Printed<'_> {
    pub(crate) fn new() -> Self {
        Printed {
            entries: Vec::new(),
            facts: HashSet::new(),
        }
    }
}

type Fields<'a> = Vec<(Binder<'a>, Expr<'a>)>;

#[derive(Drop)]
enum Line<'a> {
    Words(String),
    /// With its type.
    Entry(Binder<'a>, Expr<'a>),
}

/// There are none unless it is a record's type.
fn fields_of<'a>(x: &'a Exprs, ty: Expr<'a>) -> Option<Fields<'a>> {
    let Node::Record(Braces::Telescope, mut next) = x.node(ty) else {
        return None;
    };
    let mut fields = Vec::new();
    while let Some(it) = next {
        fields.push((it.binder, it.value));
        next = x.first_field(it.rest);
    }
    Some(fields)
}

/// There are none unless these are a join's parts.
fn ways_of<'a>(x: &'a Exprs, parts: &Fields<'a>) -> Option<Vec<Fields<'a>>> {
    let (name, mut sum) = *parts.last()?;
    if name.name != x.word(BRANCH) {
        return None;
    }
    let mut ways = Vec::new();
    while let Some((way, later)) = x.split(sum, "Either") {
        ways.push(fields_of(x, way)?);
        sum = later;
    }
    ways.push(fields_of(x, sum)?);
    Some(ways)
}

/// What an answer's `elim` has for the way at this position.
fn pattern(position: usize, is_last: bool) -> String {
    let mut pattern = String::from(if is_last { "way" } else { "inl way" });
    if position > MAX_PRINTED_DEPTH {
        return format!("{pattern}, inside {position} of `inr`");
    }
    for _ in 0..position {
        pattern = if pattern.contains(" ") {
            format!("inr ({pattern})")
        } else {
            format!("inr {pattern}")
        };
    }
    pattern
}

/// Each line has its depth.
fn lines_of_ways<'a>(x: &'a Exprs, ways: &[Fields<'a>], depth: usize) -> Vec<(usize, Line<'a>)> {
    let (mut lines, inside) = (Vec::new(), depth.saturating_add(1));
    let mut above: &[(Binder<'a>, Expr<'a>)] = &[];
    for (position, way) in ways.iter().enumerate() {
        let own = pattern(position, position.saturating_add(1) == ways.len());
        lines.push((depth, Line::Words(format!("| {own}"))));

        let (mut rest, mut last_shared) = (way.as_slice(), None);
        for earlier in above {
            match rest {
                [first, later @ ..] if first.0 == earlier.0 && first.1 == earlier.1 => {
                    (rest, last_shared) = (later, Some(first.0));
                }
                _ => break,
            }
        }
        if let Some(last) = last_shared {
            let words = format!("-- as in the way before, through {}", x.text(last.name));
            lines.push((inside, Line::Words(words)));
        }
        for &(name, ty) in rest {
            lines.push((inside, Line::Entry(name, ty)));
        }
        above = way;
    }
    lines.push((depth, Line::Words(String::from("}"))));
    lines
}

impl<'a> Builder<'a> {
    /// The names of the entries that a goal has lost since the last one, and then those that it has gained.
    pub(crate) fn changes_text(&self, printed: &mut Printed<'a>, now: &[Entry<'a>]) -> String {
        let (x, mut text) = (self.exprs, String::new());
        let before = std::mem::replace(&mut printed.entries, now.to_vec());
        for entry in &before {
            if !now.contains(entry) {
                text.push_str(if text.is_empty() {
                    "  -- no longer known: "
                } else {
                    ", "
                });
                text.push_str(&x.text(entry.binder.name));
            }
        }
        if !text.is_empty() {
            text.push('\n');
        }

        for entry in now {
            if !before.contains(entry) && !self.asked.parts.of(*entry).is_empty() {
                text.push_str(&self.entry_text(printed, *entry));
            }
        }
        text
    }

    fn entry_text(&self, printed: &mut Printed<'a>, entry: Entry<'a>) -> String {
        let (x, mut text) = (self.exprs, String::new());
        let first = Line::Entry(entry.binder, self.asked.parts.ty(x, entry));
        let mut pending = Pending::of((1usize, first));
        while let Some(next) = pending.next() {
            let (depth, line) = next;
            for _ in 0..depth.min(MAX_PRINTED_DEPTH) {
                text.push_str("  ");
            }
            match line {
                Line::Words(words) => text.push_str(&words),
                Line::Entry(name, ty) => {
                    let (start, ways) = self.start_of(printed, ty);
                    text.push_str(&format!("{} : {start}", x.text(name.name)));
                    if !ways.is_empty() {
                        pending.enter(lines_of_ways(x, &ways, depth));
                    }
                }
            }
            text.push('\n');
        }
        text
    }

    /// An entry's type up to its ways, and those. Only a join has any.
    fn start_of(&self, printed: &mut Printed<'a>, ty: Expr<'a>) -> (String, Vec<Fields<'a>>) {
        let Some(mut parts) = fields_of(self.exprs, ty) else {
            return (self.text(ty), Vec::new());
        };
        let Some(ways) = ways_of(self.exprs, &parts) else {
            return (
                format!("{{{} }}", self.parts_text(printed, &parts)),
                Vec::new(),
            );
        };
        parts.pop();
        (
            format!("{{{} {BRANCH} :", self.parts_text(printed, &parts)),
            ways,
        )
    }

    /// A type's fact is only named if one of that name is above, unless it is a lone number's range.
    fn parts_text(&self, printed: &mut Printed<'a>, parts: &Fields<'a>) -> String {
        let (x, mut text, mut fact_count) = (self.exprs, String::new(), 0usize);
        for &(_, ty) in parts {
            if self.asked.parts.is_of_a_type(ty) {
                fact_count = fact_count.saturating_add(1);
            }
        }

        for &(name, ty) in parts {
            text.push_str(&format!(" {}", x.text(name.name)));
            if !self.asked.parts.is_of_a_type(ty) || (fact_count == 1 && is_range(x, ty)) {
                text.push_str(&format!(" : {}", self.text(ty)));
            } else if printed.facts.insert(name.name.number()) {
                text.push_str(&format!(" : {}", self.fact_text(ty)));
            }
            text.push(';');
        }
        text
    }

    /// An enum's has a field for each variant, and the first shows their form.
    fn fact_text(&self, fact: Expr<'a>) -> String {
        let x = self.exprs;
        match x.first_field(fact) {
            Some(it) if x.first_field(it.rest).is_some() => {
                format!("{{ {} : {}; .. }}", x.text(it.binder.name), self.text(it.value))
            }
            _ => self.text(fact),
        }
    }
}

fn is_range<'a>(x: &'a Exprs, fact: Expr<'a>) -> bool {
    x.split(fact, "NaturalLess")
        .or(x.split(fact, "InRange"))
        .is_some()
}
