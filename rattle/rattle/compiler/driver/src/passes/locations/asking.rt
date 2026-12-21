// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `line!`, a `column!` or a `file!` in a body. The answer is in the function's code, so a function
//! that moves is checked again, as if its text had changed.

use super::expansions_around;
use crate::batch::{Batch, Member};
use crate::scope::Scope;
use base::ItemId;
use resolve::Whereabouts;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use syntax::ParsedFile;

/// All that a function's answers depend on, besides its own text.
#[derive(Drop)]
struct Anchor {
    /// That of the item in the source that is the function, or led to it.
    location: String,
    /// The expansion that has the function. Another with the same text may have its tokens from other lines.
    expansion: Option<Arc<ParsedFile>>,
}

impl Anchor {
    fn of(scope: &Scope, member: &Member) -> Option<Self> {
        if !may_ask(scope, member) {
            return None;
        }

        let expansions = expansions_around(scope, member.source);
        let (module, item) = match expansions.last() {
            Some(outermost) => (outermost.parent, outermost.span),
            None => (member.source, member.span),
        };
        let lines = scope.lines.of_module.get(&module)?;
        let (path, start) = (&lines.surroundings.path, lines.locate(item.start()));
        Some(Anchor {
            location: format!("{path} {start}"),
            expansion: expansions.first().map(|it| it.file.clone()),
        })
    }

    fn is_same(&self, other: &Anchor) -> bool {
        let is_same_expansion = match (&self.expansion, &other.expansion) {
            (Some(this), Some(that)) => Arc::ptr_eq(this, that),
            (None, None) => true,
            _ => false,
        };
        is_same_expansion && self.location == other.location
    }
}

/// That of each function that may ask.
#[derive(Drop)]
pub struct Anchors {
    of_function: HashMap<ItemId, Anchor>,
}

impl Anchors {
    pub fn new() -> Self {
        Anchors {
            of_function: HashMap::new(),
        }
    }

    /// Says whether one of the batch's has changed.
    pub fn update(&mut self, scope: &Scope, batch: &Batch) -> bool {
        let mut has_moved = false;
        for member in &batch.members {
            has_moved |= match Anchor::of(scope, member) {
                Some(anchor) => self.replace(member.id, anchor),
                None => self.of_function.remove(&member.id).is_some(),
            };
        }
        has_moved
    }

    fn replace(&mut self, function: ItemId, anchor: Anchor) -> bool {
        let differs = !matches!(self.of_function.get(&function), Some(old) if old.is_same(&anchor));
        self.of_function.insert(function, anchor);
        differs
    }
}

/// These modules, and the expansions that came from them.
pub fn with_expansions(scope: &Scope, modules: &[ItemId]) -> Vec<ItemId> {
    let (mut all, mut known) = (modules.to_vec(), HashSet::new());
    for &module in modules {
        known.insert(module);
    }
    for expansion in &scope.expansions {
        if known.contains(&expansion.parent) {
            known.insert(expansion.id);
            all.push(expansion.id);
        }
    }
    all
}

/// Only a function that has an anchor gets answers.
pub fn whereabouts<'a>(scope: &'a Scope, member: &Member) -> Option<Whereabouts<'a>> {
    if !may_ask(scope, member) {
        return None;
    }

    let expansions = expansions_around(scope, member.source);
    let module = expansions.last().map_or(member.source, |it| it.parent);
    let lines = scope.lines.of_module.get(&module)?;
    Some(Whereabouts::of_function(
        lines.surroundings.path.as_str(),
        &lines.breaks,
        expansions,
        member.span.start(),
    ))
}

fn may_ask(scope: &Scope, member: &Member) -> bool {
    match member.written.item().kind() {
        syntax::ItemKind::Function(function) => match function.body() {
            Some(body) => body.as_str().contains('!') && scope.definitions.may_ask(body.input()),
            None => false,
        },
        _ => false,
    }
}
