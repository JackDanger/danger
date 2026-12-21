// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The order of an item's bounds: each comes after those that it shares a type with.

ghost { from Rattle.resolve.specs.Scopes use Declares, IsReady, Stays, items_of };
ghost { from Rattle.resolve.specs.Terms use HasSubject, HasSubjects, HasTrait };
ghost { from RattleLemmas.Options use IfSome };

use crate::Error;
use crate::definitions::supertraits::Supertraits;
use crate::scope::bound::sharing::has_binding;
use crate::scope::path::last_segment;
use crate::scope::{Bounds, Scope, Subject, push_bound};
use crate::terms::are_same;
use base::{ItemId, SmallVec};
use syntax::{Bound, GenericArgument, Path, SegmentArguments};
use types::proved::Inference;
use types::{Head, Ty};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Rank {
    FixesFamily,
    DeclaresFamily,
    InheritsFamily,
    FixesForAnother,
    Other,
}

impl<'a> Scope<'a> {
    /// Puts each bound whose witness another may be fixed to before the rest.
    pub(crate) fn put_families_first(&mut self, pending: &mut Bounds<'a>)
        ensures keeps { Stays self.old self.new }
        ensures has { (table : _) → HasSubjects table pending.old → HasSubjects table pending.new }
    {
        let mut ranks = SmallVec::new();
        if pending.len() > 1 {
            for &(subject, bound) in pending.as_slice() {
                ranks.push(self.rank_among(known_type(subject), bound, pending));
            }
        }
        if ranks.as_slice().iter().all(|rank| *rank == Rank::Other) {
            return;
        }

        let all = std::mem::replace(pending, Bounds::new());
        for wanted in [
            Rank::FixesFamily,
            Rank::DeclaresFamily,
            Rank::InheritsFamily,
            Rank::FixesForAnother,
            Rank::Other,
        ] {
            push_ranked(&all, ranks.as_slice(), wanted, pending);
        }
    }

    /// In `I: Back + Bytes`, with `Bytes: Iterator<Item = u8>`, `Back` takes its `Item` from `Bytes`.
    fn rank_among(&mut self, subject: Option<Ty>, own: Bound<'a>, all: &Bounds<'a>) -> Rank
        ensures { Stays self.old self.new }
    {
        let rank = self.rank_of(own);
        let Some(trait_id) = self.finished_trait_in(own) else {
            return rank;
        };
        if rank != Rank::Other || self.definitions.has_associated_type(trait_id) != Ok(true) {
            return rank;
        }

        for &(other, bound) in all.as_slice() {
            if self.takes_from(known_type(other), bound, subject, trait_id) {
                return Rank::FixesForAnother;
            }
        }
        rank
    }

    fn takes_from(
        &mut self,
        other: Option<Ty>,
        bound: Bound<'a>,
        subject: Option<Ty>,
        trait_id: ItemId,
    ) -> bool
        requires { HasTrait (items_of self.old) trait_id }
        ensures { Stays self.old self.new }
    {
        if matches!((subject, other), (Some(first), Some(second)) if first != second) {
            return false;
        }
        match self.finished_trait_in(bound) {
            Some(id) => self.fixes_for(trait_id, id),
            None => false,
        }
    }

    fn finished_trait_in(&mut self, bound: Bound<'a>) -> Option<ItemId>
        ensures keeps { Stays self.old self.new }
        ensures is_trait { IfSome result (HasTrait (items_of self.old)) }
    {
        let id = self.trait_named(trait_path(bound)?).ok()?.id();
        if self.open_trait.is_none() && self.definitions.check_finished(id).is_ok() {
            Some(id)
        } else {
            None
        }
    }

    /// Whether a trait fixes an associated type of a supertrait that `other` has by another route.
    fn fixes_for(&self, trait_id: ItemId, other: ItemId) -> bool
        requires { HasTrait (items_of self.now) trait_id × HasTrait (items_of self.now) other }
    {
        let mut walk = Supertraits::new(self.definitions, trait_id);
        while let Some(implied) = walk.next() {
            if self.fixes_directly_for(implied, other)
                && !self.definitions.implies(other, implied)
            {
                return true;
            }
        }
        false
    }

    fn fixes_directly_for(&self, trait_id: ItemId, other: ItemId) -> bool
        requires { HasTrait (items_of self.now) trait_id × HasTrait (items_of self.now) other }
    {
        let item = self.items().present(trait_id);
        for index in 0..self.definitions.part_count(trait_id) {
            if let Some(parent) = self.definitions.supertrait(trait_id, index)
                && let Some((_, bound)) = self.items().part_bound(item, index as usize)
                && item.table().has(bound)
                && let Some(&last) = item.table().children_at(bound).last()
                && matches!(item.table().head_at(last), Head::Binding(_))
                && self.definitions.implies(other, parent)
            {
                return true;
            }
        }
        false
    }

    fn rank_of(&mut self, bound: Bound<'a>) -> Rank
        ensures { Stays self.old self.new }
    {
        let Some(path) = trait_path(bound) else {
            return Rank::Other;
        };
        match self.trait_named(path) {
            Ok(item) if self.items().present_trait(item.id()).has_family() => if has_binding(
                last_segment(path),
            ) {
                Rank::FixesFamily
            } else {
                Rank::DeclaresFamily
            },
            Ok(item) if self.has_family(item.id()) => Rank::InheritsFamily,
            _ => Rank::Other,
        }
    }

    /// Takes out each bound whose associated type another fixes, since that one has to come first.
    pub(crate) fn take_followers(
        &mut self,
        types: &mut Inference,
        pending: &mut Bounds<'a>,
    ) -> Bounds<'a>
        requires ready { IsReady self.old types.old }
        requires pending { HasSubjects types.old.table pending.old }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures pending { HasSubjects types.new.table pending.new }
        ensures has { HasSubjects types.new.table result }
    {
        let mut fixed = SmallVec::new();
        for &(subject, bound) in pending.as_slice() {
            for &name in fixed_names(bound).as_slice() {
                fixed.push((subject, name));
            }
        }

        let mut followers = Bounds::new();
        if fixed.is_empty() {
            return followers;
        }

        let all = std::mem::replace(pending, Bounds::new());
        for &(subject, bound) in all.as_slice() {
            let mut follows = false;
            for &(other, name) in fixed.as_slice() {
                follows = follows
                    || (!are_known_to_differ(types, subject, other)
                        && self.leaves_open(types, bound, name)
                        && self.may_be_same_subject(types, subject, other));
            }

            if follows {
                followers.push((subject, bound));
            } else {
                pending.push((subject, bound));
            }
        }
        followers
    }

    /// Whether a bound's trait has an associated type of this name, which the bound doesn't fix.
    fn leaves_open(&mut self, types: &mut Inference, bound: Bound<'a>, name: &str) -> bool
        requires { IsReady self.old types.old }
        ensures { Declares self.old self.new types.old types.new }
    {
        let Some(path) = trait_path(bound) else {
            return false;
        };
        if fixed_names(bound).as_slice().contains(&name) {
            return false;
        }
        let Ok(item) = self.trait_named(path) else {
            return false;
        };

        let anything = types.leaf(Head::Never);
        !matches!(
            self.fix(types, item.id(), name, anything),
            Err(Error::UnknownAssociatedType)
        )
    }

    /// An associated type can't be resolved before the bounds are, so it may be any other.
    fn may_be_same_subject(&mut self, types: &mut Inference, a: Subject<'a>, b: Subject<'a>) -> bool
        requires ready { IsReady self.old types.old }
        requires a { HasSubject types.old.table a }
        requires b { HasSubject types.old.table b }
        ensures { Declares self.old self.new types.old types.new }
    {
        match (self.subject_so_far(types, a), self.subject_so_far(types, b)) {
            (Some(left), Some(right)) => are_same(types, left, right),
            (None, None) => true,
            _ => false,
        }
    }
}

fn are_known_to_differ(types: &Inference, a: Subject<'_>, b: Subject<'_>) -> bool
    requires a { HasSubject types.now.table a }
    requires b { HasSubject types.now.table b }
{
    matches!((a, b), (Subject::Known(left), Subject::Known(right)) if !are_same(types, left, right))
}

fn push_ranked<'s>(all: &Bounds<'s>, ranks: &[Rank], wanted: Rank, pending: &mut Bounds<'s>)
    ensures {
        (table : _)
        → HasSubjects table all.now
        → HasSubjects table pending.old
        → HasSubjects table pending.new
    }
{
    for index in 0..all.len().min(ranks.len()) {
        if ranks[index] == wanted {
            let (subject, bound) = all.as_slice()[index];
            push_bound(subject, bound, pending);
        }
    }
}

pub(super) fn trait_path(bound: Bound<'_>) -> Option<Path<'_>> {
    match bound {
        Bound::Trait { path, .. } => Some(path),
        _ => None,
    }
}

/// The `Item` of `Iterator<Item = u8>`.
fn fixed_names<'s>(bound: Bound<'s>) -> SmallVec<&'s str> {
    let mut names = SmallVec::new();
    if let Bound::Trait { path, .. } = bound
        && let SegmentArguments::Angle(written) = last_segment(path).arguments()
    {
        for index in 0..written.len() {
            if let GenericArgument::AssociatedType { name, .. } = written.element(index) {
                names.push(name.as_str());
            }
        }
    }
    names
}

fn known_type(subject: Subject<'_>) -> Option<Ty> {
    match subject {
        Subject::Known(ty) => Some(ty),
        _ => None,
    }
}
