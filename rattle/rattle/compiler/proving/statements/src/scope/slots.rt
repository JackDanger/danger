// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A scope's slots, with what the implicit ones belong to.

ghost { from Rattle.statements.specs.Slots use IsBacked, count_of, least_path };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };

use super::{Slot, Sort, Value};
use crate::Error;
use base::checked;
use types::{DataRef, FunctionRef, TypeRef};

/// A type's slot, whose path starts at a parameter.
#[derive(Drop)]
pub struct TypeSlot {
    pub slot: Slot,
    pub ghost has_path: { 0 < length slot.path },
}

impl Clone for TypeSlot {
    ghost is_clone = { λ _ _. ⊤ };

    fn clone(&self) -> Self {
        TypeSlot {
            slot: self.slot.clone(),
        }
    }
}

impl TypeSlot {
    pub(crate) fn new(slot: &Slot) -> Self
        requires { 0 < least_path slot.now.sort }
    {
        TypeSlot { slot: slot.clone() }
    }
}

/// The type that a slot belongs to, or the bound of a `dyn`.
#[derive(Clone, Drop)]
pub(crate) struct Subject<'a> {
    pub(crate) written: Mention<'a>,
    pub(crate) value: Value<'a>,
    pub(crate) slot: Slot,
}

#[derive(Clone, Copy)]
pub(crate) enum Mention<'a> {
    InHeader(TypeRef<'a>),
    /// A struct's own type isn't in its table.
    Itself(DataRef<'a>),
    /// Nor need a type be that is in another's fields. It has no generics.
    Held(DataRef<'a>),
}

#[derive(Drop)]
pub(crate) struct Slots<'a> {
    all: Vec<Slot>,
    subjects: Vec<Subject<'a>>,
    /// The function that a closure is in.
    outer: Option<FunctionRef<'a>>,
    ghost are_backed: {
        All
          (λ it. IsBacked (length subjects) (count_of outer) it.sort it.path)
          all
    },
}

impl<'a> Clone for Slots<'a> {
    ghost is_clone = { λ _ _. ⊤ };

    fn clone(&self) -> Self {
        Slots {
            all: self.all.clone(),
            subjects: self.subjects.clone(),
            outer: self.outer,
        }
    }
}

impl<'a> Slots<'a> {
    ghost { from Rattle.statements.specs.Slots use StandsAlone, least_outer };
    ghost { from Rattle.statements.specs.Subjects use BacksSlot, HasSubject };

    pub(super) fn new() -> Self {
        Slots {
            all: Vec::new(),
            subjects: Vec::new(),
            outer: None,
        }
    }

    pub(crate) fn all(&self) -> &[Slot]
        ensures { All (BacksSlot self.now) result.now }
    {
        self.all.as_slice()
    }

    /// As many of them as there are.
    pub(crate) fn first(&self, count: usize) -> &[Slot]
        ensures { All (BacksSlot self.now) result.now }
    {
        let all = self.all();
        if count < all.len() {
            &all[..count]
        } else {
            all
        }
    }

    pub(crate) fn subjects(&self) -> &[Subject<'a>] {
        self.subjects.as_slice()
    }

    pub(crate) fn subject(&self, path: &[u32]) -> &Subject<'a>
        requires { HasSubject self.now path.now }
    {
        &self.subjects[path[0] as usize]
    }

    #[total]
    pub(super) fn find_outer(&self) -> Option<FunctionRef<'a>> {
        self.outer
    }

    pub(crate) fn outer(&self) -> FunctionRef<'a>
        requires { 1 ≤ count_of self.now.outer }
    {
        self.outer.unwrap()
    }

    pub(super) fn add(&mut self, name: &str, sort: Sort, path: &[u32]) -> Result<Slot, Error>
        requires { StandsAlone sort path.now }
        ensures { IfOk result λ it. it.sort ≡ sort }
    {
        self.check_is_unused(name)?;
        let slot = Slot {
            index: self.all.len(),
            name: String::from(name),
            sort,
            path: path.to_vec(),
        };
        self.all.push(slot.clone());
        Ok(slot)
    }

    pub(crate) fn add_subject(
        &mut self,
        name: &str,
        sort: Sort,
        written: Mention<'a>,
        value: Value<'a>,
    ) -> Result<(), Error>
        requires no_outer { least_outer sort ≡ 0 }
        requires short_path { least_path sort ≤ 1 }
    {
        self.check_is_unused(name)?;
        let slot = Slot {
            index: self.all.len(),
            name: String::from(name),
            sort,
            path: vec![checked::to_u32(self.subjects.len())],
        };
        self.subjects.push(Subject {
            written,
            value,
            slot: slot.clone(),
        });
        self.all.push(slot);
        Ok(())
    }

    pub(crate) fn add_outer(&mut self, function: FunctionRef<'a>) -> Result<(), Error> {
        let name = "outer-ghosts";
        self.check_is_unused(name)?;
        let slot = Slot {
            index: self.all.len(),
            name: String::from(name),
            sort: Sort::OuterGhosts,
            path: Vec::new(),
        };
        self.outer = Some(function);
        self.all.push(slot);
        Ok(())
    }

    pub(super) fn truncate(&mut self, count: usize) {
        self.all.truncate(count);
    }

    fn check_is_unused(&self, name: &str) -> Result<(), Error> {
        if self.all.iter().any(|slot| slot.name.as_str() == name) {
            return Err(Error::AmbiguousName);
        }
        Ok(())
    }
}
