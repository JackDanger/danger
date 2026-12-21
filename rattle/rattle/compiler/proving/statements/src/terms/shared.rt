// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes a part that a term has many times only once. A nested type's witness repeats its inner ones.

use super::{Taken, Terms};
use crate::Error;
use crate::scope::Value;
use crate::writing::{After, Draft, Wanted};
use antt::Term;
use base::Name;
use std::collections::BTreeMap;

/// A shared part is a `let` of such a name, which no other variable counts as a binder.
pub const SHARED: &str = "shared-part-";

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum View {
    ValueType,
    Source,
    Concrete,
    Members,
}

/// The parts of the term that is being written.
#[derive(Drop)]
pub(crate) struct Parts<'a> {
    picked: usize,
    /// A newer value may name one of the term's own binders.
    first_new: usize,
    is_at_root: bool,
    found: BTreeMap<(usize, View), (Value<'a>, usize)>,
    written: Vec<Term>,
}

fn name_of_part(number: usize) -> String {
    format!("{SHARED}{number}")
}

impl<'a> Terms<'a> {
    pub(crate) fn write_sharing(&mut self, whole: Draft<'a>) -> Result<Term, Error> {
        self.parts.push(Parts {
            picked: self.picked.len(),
            first_new: self.scope.value_count(),
            is_at_root: matches!(whole, Draft::Wanted(_)),
            found: BTreeMap::new(),
            written: Vec::new(),
        });
        let term = drafts::write(self, whole);
        let mut written = self.parts.pop().map(|it| it.written).unwrap_or_default();

        let mut term = term?;
        while let Some(part) = written.pop() {
            term = Term::let_in(&name_of_part(written.len()), part, term);
        }
        Ok(term)
    }

    /// Whether a term that is written here may cite a variable by how far out it is.
    fn counts_binders(&self) -> bool {
        self.function_types > 0 || self.is_erasing || !matches!(self.taken, Taken::Nowhere)
    }

    /// What identifies it, if it may be shared.
    fn part_wanted(&mut self, wanted: &Wanted<'a>) -> Option<(View, Value<'a>)> {
        let (counts_binders, picked) = (self.counts_binders(), self.picked.len());
        let parts = self.parts.last_mut()?;
        if std::mem::replace(&mut parts.is_at_root, false) {
            return None;
        }

        let (view, value) = match wanted {
            Wanted::ValueType(value, None) => (View::ValueType, value),
            Wanted::Source(value) => (View::Source, value),
            Wanted::Concrete(value) => (View::Concrete, value),
            Wanted::Members(value) => (View::Members, value),
            _ => return None,
        };
        let is_shared = value.number() < parts.first_new
            && !value.children().is_empty()
            && picked == parts.picked
            && !counts_binders;
        is_shared.then(|| (view, value.clone()))
    }

    fn written_part(&self, view: View, value: &Value<'a>) -> Option<Term> {
        let (known, number) = self.parts.last()?.found.get(&(value.number(), view))?;
        known.is_this(value).then(|| Term::Variable(Name::from_string(name_of_part(*number))))
    }

    pub(super) fn keep_part(&mut self, view: View, value: &Value<'a>, term: Term) -> Term {
        let Some(parts) = self.parts.last_mut() else {
            return term;
        };
        let number = parts.written.len();
        parts.written.push(term);
        parts
            .found
            .insert((value.number(), view), (value.clone(), number));
        Term::Variable(Name::from_string(name_of_part(number)))
    }

    pub(super) fn draft_sharing(&mut self, wanted: Wanted<'a>) -> Draft<'a> {
        let Some((view, value)) = self.part_wanted(&wanted) else {
            return self.draft_whole(wanted);
        };
        match self.written_part(view, &value) {
            Some(known) => Draft::Written(Ok(known)),
            None => self.draft_whole(wanted).then(After::Keep(view, value)),
        }
    }
}

/// Only a term that is being written has any.
impl Clone for Parts<'_> {
    fn clone(&self) -> Self {
        Parts {
            picked: self.picked,
            first_new: 0,
            is_at_root: false,
            found: BTreeMap::new(),
            written: Vec::new(),
        }
    }
}
