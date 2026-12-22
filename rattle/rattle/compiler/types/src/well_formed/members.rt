// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Testing the members of a trait or an impl.

ghost { from Rattle.types.specs.Internal.Marks use marks_of };
ghost { from Rattle.types.specs.Checks.Members use HasMembersSeen, IsMemberSeen };
ghost { from Rattle.types.specs.Checks.Reachable use IsGood };
ghost { from Rattle.types.specs.Checks.Tested use StayMarked, is_marked };
ghost { from Rattle.types.specs.Views use world_of };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use super::tested::Tested;
use super::view::trait_in;
use crate::{Item, ItemKind};
use base::ItemId;

impl Tested<'_> {
    /// Those of an impl of a trait, with the trait's declarations of them.
    pub fn reach_members(&mut self, item: &Item) -> bool
        ensures items { self.new.items.now ≡ self.old.items.now }
        ensures kept { StayMarked self.old.items.now (marks_of self.old) (marks_of self.new) }
        ensures seen {
            IsTrue result
            → HasMembersSeen
                (is_marked self.old.items.now (marks_of self.new))
                (world_of self.old.items.now [])
                item.now
        }
        ensures complete {
            (good : _)
            → IsGood self.old.items.now good
            → HasMembersSeen good (world_of self.old.items.now []) item.now
            → IsTrue result
        }
    {
        if let ItemKind::Impl(it) = item.kind()
            && let Some(header) = it.implements()
            && let Some(trait_id) = trait_in(item.table(), header)
        {
            return self.reach_each_member(trait_id, it.members());
        }
        true
    }

    fn reach_each_member(&mut self, trait_id: ItemId, members: &[ItemId]) -> bool
        ensures items { self.new.items.now ≡ self.old.items.now }
        ensures kept { StayMarked self.old.items.now (marks_of self.old) (marks_of self.new) }
        ensures seen {
            IsTrue result
            → All
                (IsMemberSeen
                  (is_marked self.old.items.now (marks_of self.new))
                  (world_of self.old.items.now [])
                  trait_id)
                members.now
        }
        ensures complete {
            (good : _)
            → IsGood self.old.items.now good
            → All (IsMemberSeen good (world_of self.old.items.now []) trait_id) members.now
            → IsTrue result
        }
    {
        for id in members {
            if !self.reach_member(trait_id, *id) {
                return false;
            }
        }
        true
    }

    fn reach_member(&mut self, trait_id: ItemId, id: ItemId) -> bool
        ensures items { self.new.items.now ≡ self.old.items.now }
        ensures kept { StayMarked self.old.items.now (marks_of self.old) (marks_of self.new) }
        ensures seen {
            IsTrue result
            → IsMemberSeen
                (is_marked self.old.items.now (marks_of self.new))
                (world_of self.old.items.now [])
                trait_id id
        }
        ensures complete {
            (good : _)
            → IsGood self.old.items.now good
            → IsMemberSeen good (world_of self.old.items.now []) trait_id id
            → IsTrue result
        }
    {
        let items = self.items();
        let Some(member) = items.find(id) else {
            return false;
        };
        let declared = trait_id.child(member.name());
        self.reach(id) && (items.find(declared).is_none() || self.reach(declared))
    }
}
