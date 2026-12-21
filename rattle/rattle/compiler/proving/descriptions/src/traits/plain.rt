// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The traits that claim nothing of an impl that writes no ghost member, and whose members' types name no
//! bound or supertrait.

use crate::Written;
use crate::clauses::name_of;
use crate::traits::{Member, ghost_members};
use base::ItemId;
use std::collections::{BTreeMap, BTreeSet};
use types::{Head, KindRef, PartRef, TraitRef};

pub(crate) fn add_plain_traits(all: &BTreeMap<ItemId, Written<'_>>, plain: &mut BTreeSet<ItemId>) {
    for written in all.values() {
        if let KindRef::Trait(it) = written.item.kind()
            && is_plain(
                &ghost_members(written.syntax),
                written.level(),
                it.get().methods(),
                all,
            )
            && !names_a_bound(&ghost_members(written.syntax), it)
        {
            plain.insert(written.item.id());
        }
    }
}

/// This looks anywhere in each member's type, comments included.
fn names_a_bound(members: &[Member<'_>], declared: TraitRef<'_>) -> bool {
    let endings = endings_of_bounds(declared);
    for member in members {
        if let Some(ty) = member.ty
            && endings.iter().any(|it| ty.as_str().contains(it.as_str()))
        {
            return true;
        }
    }
    false
}

/// The `-Shape` of `T-Shape` for each bound and supertrait, and the `-Item` of `T-Item` for each bound on a type
/// other than `Self`.
fn endings_of_bounds(declared: TraitRef<'_>) -> Vec<String> {
    let (mut seen, mut endings) = (BTreeSet::new(), Vec::new());
    let mut pending = vec![(declared, true)];
    while let Some((of, is_of_self)) = pending.pop() {
        if !seen.insert((of.id(), is_of_self)) {
            continue;
        }
        if !is_of_self || of.id() != declared.id() {
            endings.push(format!("-{}", of.item().name()));
        }

        for (index, part) in of.parts().into_iter().enumerate() {
            match part {
                PartRef::Witness(bound) => {
                    pending.push((
                        bound.of,
                        is_of_self && bound.subject.head() == Head::Parameter(0),
                    ))
                }
                PartRef::Family(family) => {
                    if !is_of_self {
                        endings.push(format!("-{}", family.item().name()));
                    }
                    for inner in family.as_trait().parts() {
                        if let PartRef::Witness(bound) = inner {
                            pending.push((bound.of, false));
                        }
                    }
                }
                // The first part is `Self`.
                PartRef::Type(name) if !is_of_self && index > 0 => endings.push(format!("-{name}")),
                PartRef::Type(_) => {}
            }
        }
    }
    endings
}

/// Each member says nothing by default, and each clause is an `ensures` that then holds.
fn is_plain(
    members: &[Member<'_>],
    level: Option<&str>,
    methods: &[ItemId],
    all: &BTreeMap<ItemId, Written<'_>>,
) -> bool {
    for member in members {
        if default_of(member, level).is_none() {
            return false;
        }
    }

    for method in methods {
        let Some(declared) = all.get(method) else {
            return false;
        };
        let syntax::ItemKind::Function(function) = declared.syntax.kind() else {
            continue;
        };
        let clauses = function.clauses();
        for index in 0..clauses.len() {
            if !ensures_a_member(function, clauses.element(index), members, level) {
                return false;
            }
        }
    }
    true
}

/// A member's default that says nothing.
#[derive(Clone, Copy, PartialEq)]
#[total]
enum Always {
    /// Like `λ _ _. ⊤`, or `λ _. Unit {l}` at the trait's level.
    True,
    /// Like `λ _. None`.
    Absent,
}

fn default_of(member: &Member<'_>, level: Option<&str>) -> Option<Always> {
    let text = member.value?.as_str().trim();
    let (binders, body) = text.strip_prefix("λ ")?.split_once(". ")?;
    if !binders.replace("_", "").trim().is_empty() {
        None
    } else if body == "⊤"
        || matches!(level, Some(it) if body == format!("Unit {{{it}}}").as_str())
    {
        Some(Always::True)
    } else if body == "None" {
        Some(Always::Absent)
    } else {
        None
    }
}

/// The `X` of `elim (X) [ None ↦ ⊤ | .. ]`, if that is all of the text.
fn condition_of(text: &str) -> Option<&str> {
    let inside = text.strip_prefix("elim (")?.strip_suffix("]")?;
    let (condition, arms) = inside.split_once(") [")?;
    let others = arms.trim().strip_prefix("None ↦ ⊤")?.trim();
    if others.starts_with("| Some ") && !others.contains("]") {
        Some(condition)
    } else {
        None
    }
}

/// Like `ensures { gives self.old result }`, or one with such a condition. Each later word has to start with a
/// variable, since any other could be an imported operator. A variable hides an operator that has its name for
/// a part.
fn ensures_a_member(
    function: syntax::Function<'_>,
    clause: syntax::Clause<'_>,
    members: &[Member<'_>],
    level: Option<&str>,
) -> bool {
    let whole = clause.text().as_str().trim();
    let (text, needed) = match condition_of(whole) {
        Some(condition) => (condition, Always::Absent),
        None => (whole, Always::True),
    };
    if clause.keyword().as_str() != "ensures" || clause.has_star() || clause.name().is_some() {
        return false;
    }
    for &byte in text.as_bytes() {
        if !byte.is_ascii_alphanumeric() && !matches!(byte, b' ' | b'_' | b'.') {
            return false;
        }
    }

    let Some((head, arguments)) = text.split_once(" ") else {
        return false;
    };
    for word in arguments.split(" ") {
        let first = word.split_once(".").map_or(word, |(it, _)| it);
        if !word.is_empty() && first != "result" && !has_parameter(function, first) {
            return false;
        }
    }

    for member in members {
        if member.name == head {
            return default_of(member, level) == Some(needed);
        }
    }
    false
}

fn has_parameter(function: syntax::Function<'_>, name: &str) -> bool {
    let parameters = function.parameters();
    for index in 0..parameters.len() {
        if name_of(function, parameters.element(index)) == name {
            return name != "_";
        }
    }
    false
}
