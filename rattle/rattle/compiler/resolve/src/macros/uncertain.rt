// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The macros in the files that are a part of the crate only if an expansion declares them.

use crate::attributes::find;
use crate::collect::Source;
use base::ItemId;
use std::collections::{HashMap, HashSet};
use syntax::{ItemKind, Walk};

#[derive(Drop)]
pub(crate) struct UncertainMacros {
    /// By the id of the module, which may be an inline one.
    members: HashMap<ItemId, Vec<Member>>,
    /// The modules with a `#![macro_use]`.
    open: HashSet<ItemId>,
}

#[derive(Drop)]
enum Member {
    Macro(String),
    /// With whether it has a `#[macro_use]`.
    Module(ItemId, bool),
}

impl UncertainMacros {
    pub(crate) fn of(sources: &[Source<'_>]) -> Self {
        let mut all = UncertainMacros {
            members: HashMap::new(),
            open: HashSet::new(),
        };
        for source in sources {
            if source.is_uncertain {
                all.add_file(source);
            }
        }
        all
    }

    fn add_file(&mut self, source: &Source<'_>) {
        let mut walk = Walk::new(source.file().items(), source.module());
        while let Some(item) = walk.next() {
            let module = *walk.context();
            match item.kind() {
                ItemKind::MacroRules { name, .. } => {
                    self.add(module, Member::Macro(String::from(name.as_str())));
                }
                ItemKind::Module { name, items, .. } => {
                    let child = module.child(name.as_str());
                    let is_marked = find(item.attributes(), "macro_use").is_some();
                    self.add(module, Member::Module(child, is_marked));
                    if let Some(inner) = items {
                        walk.enter(inner, child);
                    }
                }
                ItemKind::InnerAttribute(it) if it.name().as_str() == "macro_use" => {
                    self.open.insert(module);
                }
                _ => {}
            }
        }
    }

    fn add(&mut self, module: ItemId, member: Member) {
        let mut members = self.members.remove(&module).unwrap_or(Vec::new());
        members.push(member);
        self.members.insert(module, members);
    }

    /// The names of those that stay in scope after this module.
    pub(super) fn leaving(&self, module: ItemId, is_marked: bool) -> Vec<String> {
        let (mut names, mut seen) = (Vec::new(), HashSet::new());
        let mut pending = vec![(module, is_marked)];
        while let Some((next, has_mark)) = pending.pop() {
            if (has_mark || self.open.contains(&next))
                && seen.insert(next)
                && let Some(members) = self.members.get(&next)
            {
                for member in members {
                    match member {
                        Member::Macro(name) => names.push(name.clone()),
                        Member::Module(child, mark) => pending.push((*child, *mark)),
                    }
                }
            }
        }
        names
    }
}
