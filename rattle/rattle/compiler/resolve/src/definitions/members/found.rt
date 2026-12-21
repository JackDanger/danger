// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a search by name has found so far.

ghost { from Rattle.resolve.specs.Scopes use Stays, items_of };
ghost { from Rattle.resolve.specs.Terms use HasMember };
ghost { from RattleLemmas.Options use IfSome };

use crate::Error;
use crate::scope::Scope;
use base::ItemId;

#[derive(Clone, Copy)]
pub(super) struct Found<'n> {
    name: &'n str,
    /// With its impl or its trait.
    pub(super) member: Option<(ItemId, ItemId)>,
    pub(super) is_private: bool,
}

impl<'n> Found<'n> {
    pub(super) fn new(name: &'n str) -> Self
        ensures { result.member ≡ None }
    {
        Found {
            name,
            member: None,
            is_private: false,
        }
    }
}

impl Scope<'_> {
    pub(super) fn consider(&mut self, owner: ItemId, found: &mut Found<'_>) -> Result<(), Error>
        requires { IfSome found.old.member (HasMember (items_of self.old)) }
        ensures keeps { Stays self.old self.new }
        ensures found { IfSome found.new.member (HasMember (items_of self.old)) }
    {
        let id = owner.child(found.name);
        self.note_read(id);
        let Some((member, outer)) = self.definitions().member_and_owner(owner, found.name) else {
            return Ok(());
        };

        if self.has_loose_twin(member) {
            return Ok(());
        } else if !self.can_see_member(outer, member) {
            found.is_private = true;
        } else if found.member.unwrap_or((owner, id)).0 != owner {
            return Err(Error::AmbiguousName);
        } else {
            found.member = Some((owner, member.id()));
        }
        Ok(())
    }
}
