// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Testing a function's own items against the crate's.

ghost { from Rattle.types.specs.Internal.LocalIndex use IsIndexOf };
ghost { from Rattle.types.specs.Internal.Marks use marks_of };
ghost { from Rattle.types.specs.Internal.Viewing use seen };
ghost { from Rattle.types.specs.Checks.Kinds use IsScope, asked_at, family_in, parameter_count };
ghost {
  from Rattle.types.specs.Checks.Locals use
    AreLocals, IsAlike, IsReachedFrom, IsSeenWorld, IsSimple, MayBeLocal, MayComeFirst
};
ghost { from Rattle.types.specs.Layout.Lookup use item_at };
ghost {
  from Rattle.types.specs.Checks.Reachable use
    AreGoodLocals, AreShared, IsGood, has_passed, or_local
};
ghost { from Rattle.types.specs.Checks.Tested use NamesSeen, StayMarked };
ghost { from Rattle.types.specs.Views use real_count, world_of };
ghost { from RattleLemmas.Options use IsSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use super::items::{ask_alike, is_kinded_in_scope};
use super::local_index::{LocalIndex, first_positions};
use super::tested::Tested;
use super::view::{View, lifetime_count, parameter_count, parts_of, real_count, trait_in};
use crate::{Item, ItemKind, Items, Part, Sort};
use base::ItemId;

impl View<'_> {
    /// Whether these may be a function's own items. It tests what they lead to as well.
    pub fn is_world(tested: &mut Tested<'_>, local: &[Item]) -> bool
        ensures items { tested.new.items.now ≡ tested.old.items.now }
        ensures kept { StayMarked tested.old.items.now (marks_of tested.old) (marks_of tested.new) }
        ensures locals {
            IsTrue result → AreLocals tested.old.items.now (marks_of tested.new) local.now
        }
        ensures world {
            IsTrue result → IsSeenWorld tested.old.items.now (marks_of tested.new) local.now
        }
        ensures complete {
            (good : _)
            → IsGood tested.old.items.now good
            → AreGoodLocals tested.old.items.now good local.now
            → IsTrue result
        }
        ensures passed {
            IsTrue result
            → let good = has_passed tested.old.items.now (marks_of tested.new) in
              IsGood tested.old.items.now good × AreGoodLocals tested.old.items.now good local.now
        }
    {
        let positions = first_positions(local);
        if !reach_from_all(tested, local, LocalIndex::new(&positions)) {
            return false;
        }
        may_come_first(tested.items(), local)
    }
}

fn reach_from_all<'b, 't: 'b>(
    tested: &mut Tested<'t>,
    local: &'b [Item],
    by_id: LocalIndex<'b>,
) -> bool
    requires { IsIndexOf by_id local.now }
    ensures items { tested.new.items.now ≡ tested.old.items.now }
    ensures kept { StayMarked tested.old.items.now (marks_of tested.old) (marks_of tested.new) }
    ensures reached {
        IsTrue result
        → All (IsReachedFrom tested.old.items.now (marks_of tested.new) local.now) local.now
    }
    ensures each {
        IsTrue result → All (MayBeLocal (world_of tested.old.items.now local.now)) local.now
    }
    ensures complete {
        (good : _)
        → IsGood tested.old.items.now good
        → AreGoodLocals tested.old.items.now good local.now
        → IsTrue result
    }
{
    for it in local {
        if !reach_from(tested, local, by_id, it) {
            return false;
        }
    }
    true
}

fn reach_from<'b, 't: 'b>(
    tested: &mut Tested<'t>,
    local: &'b [Item],
    by_id: LocalIndex<'b>,
    item: &Item,
) -> bool
    requires { IsIndexOf by_id local.now }
    ensures items { tested.new.items.now ≡ tested.old.items.now }
    ensures kept { StayMarked tested.old.items.now (marks_of tested.old) (marks_of tested.new) }
    ensures reached {
        IsTrue result → IsReachedFrom tested.old.items.now (marks_of tested.new) local.now item.now
    }
    ensures may { IsTrue result → MayBeLocal (world_of tested.old.items.now local.now) item.now }
    ensures complete {
        (good : _)
        → IsGood tested.old.items.now good
        → AreShared tested.old.items.now good local.now
        → MayBeLocal (world_of tested.old.items.now local.now) item.now
        → NamesSeen (or_local good local.now) item.now.table
        → (IsSome (item_at tested.old.items.now item.now.path.id) → IsTrue (good item.now.path.id))
        → IsTrue result
    }
{
    if !tested.reach_scope(local, by_id, item.table(), item.generics()) {
        return false;
    }
    if !may_be_local(tested.view(local).indexed(by_id), item) {
        return false;
    }
    if tested.items().find(item.id()).is_none() {
        return true;
    }
    tested.reach(item.id())
}

pub fn may_come_first(items: &Items, local: &[Item]) -> bool
    ensures { IsTrue result ↔ All (MayComeFirst items.now) (take (real_count local.now) local.now) }
{
    may_all_hide(items, &local[..real_count(local)])
}

fn may_all_hide(items: &Items, reals: &[Item]) -> bool
    ensures { IsTrue result ↔ All (MayComeFirst items.now) reals.now }
{
    for real in reals {
        if !may_hide(items, real) {
            return false;
        }
    }
    true
}

fn may_hide(items: &Items, real: &Item) -> bool
    ensures { IsTrue result ↔ MayComeFirst items.now real.now }
{
    if let Some(hidden) = items.find(real.id()) {
        return Sort::of(hidden) == Sort::Data && is_alike(hidden, real);
    }
    true
}

fn is_alike(old: &Item, new: &Item) -> bool
    ensures { IsTrue result ↔ IsAlike old.now new.now }
{
    Sort::of(new) == Sort::of(old)
        && lifetime_count(new) == lifetime_count(old)
        && parameter_count(new) == parameter_count(old)
        && new.generics().inherited() == old.generics().inherited()
        && ask_the_same(old, new)
}

pub(super) fn ask_the_same(old: &Item, new: &Item) -> bool
    requires { parameter_count new.now ≡ parameter_count old.now }
    ensures { IsTrue result ↔ ((index : ℕ) → asked_at new.now index ≡ asked_at old.now index) }
{
    ask_alike(new, 0, old, 0, parameter_count(old))
}

fn may_be_local(view: View<'_>, item: &Item) -> bool
    requires { IsScope (seen view) item.now.table item.now.generics }
    ensures { IsTrue result ↔ MayBeLocal (seen view) item.now }
{
    if let ItemKind::Impl(it) = item.kind()
        && let Some(header) = it.implements()
        && let Some(id) = trait_in(item.table(), header)
        && !is_simple(view, id)
    {
        return false;
    }
    Sort::of(item) != Sort::Trait && is_kinded_in_scope(view, item)
}

fn is_simple(view: View<'_>, id: ItemId) -> bool
    ensures { IsTrue result ↔ IsSimple (seen view) id }
{
    view.is_plain(id) && matches!(view.find(id), Some(item) if are_no_families(parts_of(item)))
}

fn are_no_families(parts: &[Part]) -> bool
    ensures { IsTrue result ↔ All (λ part. family_in part ≡ None) parts.now }
{
    for it in parts {
        if matches!(it, Part::Family(_)) {
            return false;
        }
    }
    true
}
