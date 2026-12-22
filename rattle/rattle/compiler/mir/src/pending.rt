// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checking packed bytes, once, so that reading them can't fail.

ghost { from Rattle.mir.specs.Internal.Shape use Kind };
ghost { from Rattle.mir.specs.Internal.Sound use Pays, accepts, is_sound, size_of };
ghost { from RattleLemmas.Options use OnNone };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::bytes::Reader;
use crate::pack::Pack;
use crate::raw::RawList;
use crate::{Constant, Statement};
use std::marker::Model;

/// The bodies and aggregates that a check has found and not yet looked into. Keeping them here
/// lets it go to any depth without recursing.
#[derive(Drop)]
pub struct Pending<'a> {
    /// The next body, which saves most functions an allocation.
    next: RawList<'a>,
    bodies: Vec<RawList<'a>>,
    aggregates: Vec<RawList<'a>>,
}

impl<'a> Model for Pending<'a> {
    ghost { from Rattle.mir.specs.Internal.Sound use Owed, owed_of };

    ghost Value = { Owed };

    ghost Pending = {
        λ next bodies aggregates. owed_of next bodies aggregates
    };
}

impl<'a> Pending<'a> {
    fn new() -> Self
        ensures { IsTrue result.are_sound }
    {
        Pending {
            next: RawList::empty(),
            bodies: Vec::new(),
            aggregates: Vec::new(),
        }
    }

    #[inline]
    pub(crate) fn add_body(&mut self, body: RawList<'a>)
        ensures sound {
            self.new.are_sound ≡ (is_sound Kind.statements body && self.old.are_sound)
        }
        ensures size { self.new.size ≤ self.old.size + size_of body }
    {
        if self.next.len() == 0 {
            self.next = body;
        } else if body.len() > 0 {
            self.bodies.push(body);
        }
    }

    pub(crate) fn add_aggregate(&mut self, fields: RawList<'a>)
        ensures sound {
            self.new.are_sound ≡ (is_sound Kind.constants fields && self.old.are_sound)
        }
        ensures size { self.new.size ≡ self.old.size + size_of fields }
    {
        self.aggregates.push(fields);
    }

    #[inline(always)]
    fn take_body(&mut self) -> Option<RawList<'a>>
        ensures pays { Pays Kind.statements result self.old self.new }
        ensures last { OnNone result (IsTrue self.new.are_bodies_sound) }
    {
        if self.next.len() > 0 {
            return Some(std::mem::replace(&mut self.next, RawList::empty()));
        }
        self.bodies.pop()
    }

    fn take_aggregate(&mut self) -> Option<RawList<'a>>
        requires { IsTrue self.old.are_bodies_sound }
        ensures pays { Pays Kind.constants result self.old self.new }
        ensures last { OnNone result (IsTrue self.new.are_sound) }
    {
        self.aggregates.pop()
    }

    fn are_sound(mut self) -> bool
        ensures { result ≡ self.are_sound }
    {
        'lists: loop {
            let is_accepted = if let Some(body) = self.take_body() {
                body.check_all::<Statement<'a>>(&mut self)
            } else if let Some(fields) = self.take_aggregate() {
                fields.check_all::<Constant<'a>>(&mut self)
            } else {
                return true;
            };
            if !is_accepted {
                return false;
            }
        }
    }
}

pub(crate) fn is_accepted<'a, T: Pack<'a>>(bytes: &'a [u8]) -> bool
    ensures { result ≡ accepts T-Parse.shape bytes.now }
{
    let mut pending = Pending::new();
    T::check(&mut Reader::new(bytes), &mut pending) && pending.are_sound()
}
