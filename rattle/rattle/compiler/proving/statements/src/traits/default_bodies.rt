// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The ghost members that a method's default body takes at their defaults.
//!
//! Such a body is otherwise proved for any members. But it couldn't show `ensures { gives self.now result }`
//! of a `gives` that the trait says nothing else about.

use super::{Member, ghost_members};
use crate::Summaries;
use crate::clauses::{all_clauses, plain_clauses};
use crate::stating::Written;
use crate::summary::Wording;
use antt::Location;
use base::Name;
use syntax::ItemKind;
use types::{FunctionRef, ImplRef, Implementation, KindRef, OwnerRef, TraitRef};

/// What follows the name of each of `ensures`' definitions at those members.
pub const BY_DEFAULT: &str = "-by-default";

/// It is empty for anything but a trait's method with a body.
pub fn relied_defaults(summaries: &Summaries, function: FunctionRef<'_>) -> Vec<Name> {
    let mut names = Vec::new();
    if let OwnerRef::Trait(of, _) = &function.owner()
        && let Ok(summary) = summaries.required(of.id())
    {
        let part = part_for(function.item().name());
        for wording in &summary.wordings {
            if wording.part.as_str() == part.as_str() {
                names.push(wording.text.clone());
            }
        }
    }
    names
}

fn part_for(method: &str) -> Name {
    Name::new(&format!("{method}{BY_DEFAULT}"))
}

/// Adds an entry to a trait's wordings for each such member.
pub(super) fn note_relied(declared: syntax::Item<'_>, wordings: &mut Vec<Wording>) {
    let (ghosts, methods) = (ghost_members(Some(declared)), methods_in(declared));

    // A default is left out, since it claims nothing.
    let mut texts = Vec::new();
    for member in &ghosts {
        if let Some(ty) = member.ty {
            texts.push(ty.as_str());
        }
    }
    for method in &methods {
        for clause in all_clauses(Some(*method)) {
            texts.push(clause.text().as_str());
        }
    }

    for method in &methods {
        let ItemKind::Function(function) = method.kind() else {
            continue;
        };
        for clause in plain_clauses(Some(*method), "ensures") {
            let text = clause.text().as_str();
            for member in &ghosts {
                if function.body().is_some()
                    && member.value.is_some()
                    && rests_on(text, member.name)
                    && mentions(&texts, member.name) == mentions(&[text], member.name)
                {
                    let part = part_for(function.name().as_str());
                    wordings.push(Wording::unparsed(part.as_str(), member.name));
                }
            }
        }
    }
}

/// A final method is no part of a bound, so it says nothing of a member.
fn methods_in<'a>(declared: syntax::Item<'a>) -> Vec<syntax::Item<'a>> {
    let mut methods = Vec::new();
    if let ItemKind::Trait(it) = declared.kind() {
        let members = it.members();
        for index in 0..members.len() {
            let member = members.element(index);
            if !member.is_final() {
                methods.push(member);
            }
        }
    }
    methods
}

/// Whether a text just applies a name, as `f x y.now` does, or is an equation between applications that has it.
fn rests_on(text: &str, name: &str) -> bool {
    let (left, right) = text.split_once("≡").unwrap_or(("", text));
    if !is_only_names(left) || !is_only_names(right) {
        return false;
    }

    let (is_equation, mut is_first) = (!left.is_empty(), true);
    for word in text.split(|it: char| matches!(it, ' ' | '\n' | '(' | ')')) {
        if (is_equation || is_first) && word.split(".").next() == Some(name) {
            return true;
        }
        is_first = is_first && word.is_empty();
    }
    false
}

fn is_only_names(text: &str) -> bool {
    for &byte in text.as_bytes() {
        if !is_in_name(byte) && !matches!(byte, b' ' | b'\n' | b'.' | b'-' | b'(' | b')') {
            return false;
        }
    }
    true
}

pub(crate) fn is_in_name(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

fn mentions(texts: &[&str], name: &str) -> usize {
    let mut count = 0usize;
    for text in texts {
        let mut word = Vec::new();
        for &byte in text.as_bytes() {
            if is_in_name(byte) {
                word.push(byte);
            } else {
                count = count.saturating_add((word.as_slice() == name.as_bytes()) as usize);
                word.clear();
            }
        }
        count = count.saturating_add((word.as_slice() == name.as_bytes()) as usize);
    }
    count
}

/// The value of the first such member that an impl gives, though it inherits the body.
pub(super) fn find_overridden(
    written: &Written<'_>,
    implementation: ImplRef<'_>,
    of: TraitRef<'_>,
    given: &[Member<'_>],
) -> Option<Location> {
    let summaries = written.summaries;
    for method in of.methods() {
        let relied = relied_defaults(summaries, method);
        if relied.is_empty() || !inherits(implementation, method) {
            continue;
        }

        for member in given {
            if let Some(value) = member.value
                && relied.contains(&Name::new(member.name))
            {
                return Some(written.location_of(value));
            }
        }
        for name in &relied {
            if summaries.is_specified(written.item, name.as_str()) {
                return Some(written.location());
            }
        }
    }
    None
}

fn inherits(implementation: ImplRef<'_>, method: FunctionRef<'_>) -> bool {
    let id = implementation.id().child(method.item().name());
    if let Some(own) = implementation.item().items().find(id)
        && let KindRef::Function(function) = &own.kind()
    {
        return matches!(function.get().implementation(), Implementation::Derived);
    }
    true
}
