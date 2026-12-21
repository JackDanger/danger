// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which variables share a slot of the frame. No `await` keeps two of one slot's.
//!
//! A resident is a variable whose home is the frame, and it has its slot while it is in scope. Any other
//! has one only from the first `await` that keeps it to the last.

use crate::frame::parameters::ParameterFields;
use crate::place::Place;
use body::Variable;
use std::collections::HashMap;
use std::mem::{replace, swap};
use types::Ty;

#[derive(Clone, Copy)]
pub(crate) struct Member {
    pub(crate) variable: Variable,
    pub(crate) ty: Ty,
}

#[derive(Drop)]
pub(crate) struct Sharing {
    /// The members of each slot that needs a field of its own.
    pub(crate) own: Vec<Vec<Member>>,
    /// Each has a parameter, and then the variables that use its field.
    pub(crate) in_parameters: Vec<Vec<Variable>>,
}

/// A block's captures, whose field is left to the future among them.
#[derive(Clone, Copy)]
struct TakenApart {
    captures: Place,
    future: Place,
    ty: Ty,
}

#[derive(Drop)]
pub(crate) struct Slots {
    taken_apart: Option<TakenApart>,
    residents: Residents,
    /// In order, each with the first `await` that keeps it.
    copies: Vec<(Member, usize)>,
    /// The last, by variable.
    last_kept: HashMap<u32, usize>,
}

impl Slots {
    pub fn new() -> Self {
        Slots {
            taken_apart: None,
            residents: Residents {
                in_scope: Vec::new(),
                closed: Vec::new(),
            },
            copies: Vec::new(),
            last_kept: HashMap::new(),
        }
    }

    pub fn take_apart(&mut self, captures: Place, future: Place, ty: Ty) {
        self.taken_apart = Some(TakenApart {
            captures,
            future,
            ty,
        });
    }

    pub fn is_taken_apart(&self, place: Place) -> bool {
        matches!(self.taken_apart, Some(it) if it.captures == place)
    }

    pub fn is_capture(&self, place: Place) -> bool {
        matches!(self.taken_apart, Some(it) if it.future == place)
    }

    /// `index` is its position among all the variables in scope.
    pub fn add_resident(&mut self, member: Member, size: u64, index: usize) {
        let members = vec![member];
        self.residents
            .in_scope
            .push((index, Slot { size, members }));
    }

    /// The variables in scope from `start` on leave it.
    #[inline(always)]
    pub fn end_scope(&mut self, start: usize) {
        if self.residents.has_any_from(start) {
            self.residents.end_scope(start);
        }
    }

    /// The `await` at this position keeps a copy of the variable.
    pub fn add_copy(&mut self, member: Member, position: usize) {
        if self
            .last_kept
            .insert(member.variable.index(), position)
            .is_none()
        {
            self.copies.push((member, position));
        }
    }

    /// A parameter's copy is in the field that it had from the start.
    pub fn keep_parameter(&mut self, parameter: Variable, position: usize) {
        self.last_kept.insert(parameter.index(), position);
    }

    /// Every scope has ended.
    pub fn finish(mut self, parameters: &[Member]) -> Sharing {
        let (mut own, mut fields) = (self.slots_of_copies(), self.vacant_among(parameters));

        // A slot with one member goes first, since nothing is left of it.
        let mut of_residents = self.residents.take_closed();
        of_residents.sort_by_key(|it| it.members.len() > 1);
        for slot in &of_residents {
            own.push(fields.take_in(&slot.members));
        }
        Sharing {
            own,
            in_parameters: fields.finish(),
        }
    }

    fn vacant_among(&self, parameters: &[Member]) -> ParameterFields {
        let mut fields = ParameterFields::new();
        for &parameter in parameters {
            if !self.last_kept.contains_key(&parameter.variable.index()) {
                let ty = self.taken_apart.map_or(parameter.ty, |it| it.ty);
                fields.add_vacant(Member { ty, ..parameter });
            }
        }
        fields
    }

    fn slots_of_copies(&self) -> Vec<Vec<Member>> {
        let mut it = Copies {
            slots: Vec::new(),
            position: 0,
            taken: Vec::new(),
            free: HashMap::new(),
        };
        for &(member, first) in &self.copies {
            if let Some(&last) = self.last_kept.get(&member.variable.index()) {
                it.advance_to(first);
                it.add(member, last);
            }
        }
        replace(&mut it.slots, Vec::new())
    }
}

#[derive(Drop)]
struct Slot {
    /// Of its largest member.
    size: u64,
    members: Vec<Member>,
}

#[derive(Drop)]
struct Residents {
    in_scope: Vec<(usize, Slot)>,
    /// The slots of the scopes that have ended, smallest first, by how many residents were around them.
    closed: Vec<(usize, Vec<Slot>)>,
}

impl Residents {
    #[inline(always)]
    fn has_any_from(&self, start: usize) -> bool {
        matches!(self.in_scope.last(), Some(it) if it.0 >= start)
    }

    fn end_scope(&mut self, start: usize) {
        let mut slots = self.take_closed();
        while self.has_any_from(start)
            && let Some((_, own)) = self.in_scope.pop()
        {
            insert_by_size(&mut slots, own);
        }

        let earlier = self.take_closed();
        self.closed
            .push((self.in_scope.len(), overlay(earlier, slots)));
    }

    /// Those of the scopes that are directly inside the last resident's.
    fn take_closed(&mut self) -> Vec<Slot> {
        if matches!(self.closed.last(), Some(it) if it.0 == self.in_scope.len())
            && let Some((_, slots)) = self.closed.pop()
        {
            slots
        } else {
            Vec::new()
        }
    }
}

fn insert_by_size(slots: &mut Vec<Slot>, slot: Slot) {
    let size = slot.size;
    let index = slots.partition_point(|it| it.size <= size);
    slots.insert(index, slot);
}

/// For two scopes that exclude each other. Pairing the largest with the largest wastes the least.
fn overlay(mut more: Vec<Slot>, mut fewer: Vec<Slot>) -> Vec<Slot> {
    if more.len() < fewer.len() {
        swap(&mut more, &mut fewer);
    }
    let mut paired = Vec::new();
    while let Some(second) = fewer.pop()
        && let Some(first) = more.pop()
    {
        paired.push(join(first, second));
    }
    paired.reverse();
    more.append(&mut paired);
    more
}

fn join(mut more: Slot, mut fewer: Slot) -> Slot {
    if more.members.len() < fewer.members.len() {
        swap(&mut more, &mut fewer);
    }
    more.size = more.size.max(fewer.size);
    more.members.append(&mut fewer.members);
    more
}

/// Only copies of one type share a slot.
#[derive(Drop)]
struct Copies {
    slots: Vec<Vec<Member>>,
    position: usize,
    taken: Vec<Taken>,
    free: HashMap<Ty, Vec<usize>>,
}

#[derive(Clone, Copy)]
struct Taken {
    slot: usize,
    ty: Ty,
    until: usize,
}

impl Copies {
    fn advance_to(&mut self, position: usize) {
        if replace(&mut self.position, position) == position {
            return;
        }
        for &it in &replace(&mut self.taken, Vec::new()) {
            if position <= it.until {
                self.taken.push(it);
            } else if let Some(free) = self.free.get_mut(&it.ty) {
                free.push(it.slot);
            } else {
                self.free.insert(it.ty, vec![it.slot]);
            }
        }
    }

    fn add(&mut self, member: Member, until: usize) {
        let slot = self.take_free(member.ty).unwrap_or(self.slots.len());
        match self.slots.get_mut(slot) {
            Some(members) => members.push(member),
            None => self.slots.push(vec![member]),
        }
        self.taken.push(Taken {
            slot,
            ty: member.ty,
            until,
        });
    }

    fn take_free(&mut self, ty: Ty) -> Option<usize> {
        self.free.get_mut(&ty)?.pop()
    }
}
