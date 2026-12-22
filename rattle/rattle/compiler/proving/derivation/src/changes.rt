// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which places get a new value between two points.

ghost { from Rattle.derivation.specs.Handles.Sizes use ChangeCount };
ghost {
  from Rattle.derivation.specs.Handles.Tables use
    HasPath, change_needs, most, option_needs, path_needs
};
ghost { from RattleLemmas.Quantifiers use All };

use crate::context::Context;
use crate::path::{Path, Paths};
use crate::set::Set;
use base::{Id, IdVec};
use body::Variable;
use std::marker::Model;

/// A change, or only a mark. Each leads back to the one before it on the same way through the body.
#[derive(Clone, Copy)]
pub(crate) struct Change;

#[derive(Clone, Copy)]
struct Entry {
    path: Option<Path>,
    earlier: Id<Change>,
    /// By the summary that is being made.
    is_seen: bool,
}

#[derive(Drop)]
pub(crate) struct Changes {
    changes: IdVec<Change, Entry>,
    ghost invariant: {
        All (λ change. change.earlier < length changes) changes
    },
}

impl Model for Changes {
    ghost Value = { ChangeCount };

    ghost Changes = {
        λ changes. record { len = length changes; paths = most change_needs changes }
    };
}

impl Changes {
    /// Change 0 marks the function's start.
    pub(crate) fn with_capacity(capacity: usize) -> Self
        ensures len { 0 < result.len }
        ensures paths { result.paths ≡ 0 }
    {
        let mut changes = IdVec::with_capacity(capacity);
        changes.push(Entry {
            path: None,
            earlier: Id::new(0),
            is_seen: false,
        });
        Changes { changes }
    }

    #[inline]
    pub(crate) fn add(&mut self, earlier: Id<Change>, path: Option<Path>) -> Id<Change>
        requires { earlier < self.old.len }
        ensures grows { self.old.len ≤ self.new.len }
        ensures id { result < self.new.len }
        ensures paths { self.new.paths ≤ max self.old.paths (option_needs path) }
    {
        self.changes.push(Entry {
            path,
            earlier,
            is_seen: false,
        })
    }

    pub(crate) fn add_all(&mut self, earlier: Id<Change>, changed: &[Path]) -> Id<Change>
        requires { earlier < self.old.len }
        ensures grows { self.old.len ≤ self.new.len }
        ensures id { result < self.new.len }
        ensures paths { self.new.paths ≤ max self.old.paths (most path_needs changed.now) }
    {
        let mut last = earlier;
        for path in changed {
            last = self.add(last, Some(*path));
        }
        last
    }

    pub(crate) fn insert_before(&mut self, mark: Id<Change>, changed: &[Path])
        requires { mark < self.old.len }
        ensures grows { self.old.len ≤ self.new.len }
        ensures paths { self.new.paths ≤ max self.old.paths (most path_needs changed.now) }
    {
        let earlier = self.add_all(self.get(mark).earlier, changed);
        self.set(
            mark,
            Entry {
                earlier,
                ..self.get(mark)
            },
        );
    }

    fn get(&self, id: Id<Change>) -> Entry
        requires { id < self.now.len }
        ensures earlier { result.earlier < self.now.len }
        ensures path { change_needs result ≤ self.now.paths }
    {
        *self.changes.at(id)
    }

    fn set(&mut self, id: Id<Change>, change: Entry)
        requires id { id < self.old.len }
        requires earlier { change.earlier < self.old.len }
        requires path { change_needs change ≤ self.old.paths }
        ensures len { self.new.len ≡ self.old.len }
        ensures paths { self.new.paths ≤ self.old.paths }
    {
        *self.changes.at_mut(id) = change;
    }

    /// The outermost paths that change after `start`, on the way to any of `ends`, in the variables
    /// that `after` has or that are `flagged`.
    pub(crate) fn summarize(
        &mut self,
        paths: &Paths,
        start: Id<Change>,
        ends: &[Id<Change>],
        after: &Context,
        flagged: &Set<Variable>,
    ) -> Vec<Path>
        requires paths { self.old.paths ≤ paths.now.len }
        requires ends { All (λ end. end < self.old.len) ends.now }
        ensures len { self.new.len ≡ self.old.len }
        ensures paths { self.new.paths ≤ self.old.paths }
        ensures changed { most path_needs result ≤ paths.now.len }
    {
        let mut changed = Vec::new();
        for end in ends {
            let mut id = *end;
            while id != start && !self.get(id).is_seen {
                let change = self.get(id);
                self.set(
                    id,
                    Entry {
                        is_seen: true,
                        ..change
                    },
                );
                if let Some(path) = change.path
                    && (after.has(paths.at(path).root) || flagged.contains(paths.at(path).root))
                {
                    insert_outermost(paths, &mut changed, paths.unconditional_prefix(path));
                }
                id = change.earlier;
            }
        }
        self.unmark(ends);
        changed
    }

    /// What a summary has seen is on the way to one of its ends.
    fn unmark(&mut self, ends: &[Id<Change>])
        requires { All (λ end. end < self.old.len) ends.now }
        ensures len { self.new.len ≡ self.old.len }
        ensures paths { self.new.paths ≤ self.old.paths }
    {
        for end in ends {
            let mut id = *end;
            while self.get(id).is_seen {
                let change = self.get(id);
                self.set(
                    id,
                    Entry {
                        is_seen: false,
                        ..change
                    },
                );
                id = change.earlier;
            }
        }
    }
}

/// Keeps the list in the order of its variables.
fn insert_outermost(paths: &Paths, list: &mut Vec<Path>, path: Path)
    requires list { All (HasPath paths.now) list.old }
    requires path { HasPath paths.now path }
    ensures { All (HasPath paths.now) list.new }
{
    for index in (0..list.len()).rev() {
        let known = list[index];
        if paths.may_contain(known, path) {
            return;
        } else if paths.may_contain(path, known) {
            list.remove(index);
        }
    }

    let mut index = list.len();
    while index > 0 && paths.at(list[index - 1]).root.index() > paths.at(path).root.index() {
        index -= 1;
    }
    list.insert(index, path);
}
