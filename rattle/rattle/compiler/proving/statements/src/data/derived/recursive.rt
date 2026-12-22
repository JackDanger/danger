// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A derive on a recursive type. Its members come from those of its leaves, by an induction in core's
//! `specs/Derive/Recursion.antt`. Its method is then proved about one layer, whose fields have those members.

use crate::data::Ring;
use crate::data::derived::{deriving_module, find_impl, members_of};
use crate::data::rings::rings;
use crate::names::{Library, Named, list};
use crate::scope::Value;
use crate::stating::{Stated, Written};
use crate::terms::{Selection, Terms};
use crate::{Error, Feature};
use antt::Term;
use base::ItemId;
use types::{DataRef, Origin, TraitRef};

#[derive(Drop)]
pub(super) struct Deriving<'w, 'a> {
    pub written: &'w Written<'a>,
    pub terms: Terms<'a>,
    pub of: TraitRef<'a>,
    pub ty: DataRef<'a>,
    /// The type, at the impl's parameters.
    pub whole: Value<'a>,
    pub ring: Ring<'a>,
    /// For a hash, the number of variants.
    pub positions: Option<usize>,
}

impl<'w, 'a> Deriving<'w, 'a> {
    /// The shape is what a type that doesn't recur would pass.
    pub fn define(&mut self, shape: Term, stated: &mut Stated) -> Result<(), Error> {
        // A layer has its variants in written order.
        for member in &self.ring.members {
            if !member.ty.get().discriminants().is_empty() {
                return Err(Error::Unsupported(Feature::DeriveOnType));
            }
        }

        let leader = self.ring.leader.id();
        if !stated.inductions.contains(&leader) {
            stated.inductions.push(leader);
            self.ring
                .define_induction(self.written, &deriving_module(self.of), stated)?;
        }

        for member in self.ring.ids() {
            self.derive_of(member)?;
        }
        if leader == self.ty.id() {
            self.define_leaves(stated)?;
        }

        let (ty, members) = (
            self.of_trait("Has").apply(self.values()?),
            self.by_induction("recursive")?,
        );
        self.define_part("derived", ty, members, stated)?;

        match self.of.methods().first().copied() {
            Some(method) => self.define_steps(method.item().name(), shape, stated),
            None => Ok(()),
        }
    }

    /// The laws go by one induction on the whole ring, so each member has to derive the trait.
    fn derive_of(&mut self, member: ItemId) -> Result<Value<'a>, Error> {
        let mention = *self.ring.mentions.get(&member).ok_or(Error::NeedsModel)?;
        let ty = mention.evaluate(&mut self.terms.scope, &self.whole.arguments())?;
        let witness = find_impl(&mut self.terms.scope, self.of, &ty)?;
        if matches!(witness.as_impl(), Some(it) if it.get().origin() == Origin::Derived) {
            Ok(witness)
        } else {
            Err(Error::Unsupported(Feature::DeriveInRing))
        }
    }

    /// The leader's impl has `each`, the members of all the ring's leaves.
    fn define_leaves(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let (mut leaves, mut each) = (self.ring.leaves.clone(), Named::new().into_record());
        while let Some(leaf) = leaves.pop() {
            let leaf = leaf.evaluate(&mut self.terms.scope, &self.whole.arguments())?;
            each = Term::pair(
                members_of(self.written.summaries, &mut self.terms, self.of, &leaf)?,
                each,
            );
        }

        let ty = rings("Each")
            .apply(self.of_trait("Has"))
            .apply(self.of_type(self.ring.leader, "leaves")?);
        self.define_part("each", ty, each, stated)
    }

    fn define_steps(
        &mut self,
        method: &str,
        shape: Term,
        stated: &mut Stated,
    ) -> Result<(), Error> {
        let same = Term::lambda("this-layer", Term::Innermost(0));
        let of_layer = self
            .of_trait("derive")
            .apply(self.layer()?)
            .apply(shape)
            .apply(same);

        let unfolded = Named::new()
            .with("Layer", self.layer()?)
            .with("view", self.of_type(self.ty, "layer")?)
            .with(
                "steps",
                Term::project(self.with_positions(of_layer), "steps"),
            )
            .with("member", Term::project(self.part("derived")?, method))
            .with("unfolds", self.by_induction("unfold")?);

        let name = if self.positions.is_some() {
            "UnfoldedHash"
        } else {
            "Unfolded"
        };
        let ty = self.word(name).apply(self.values()?);
        self.define_part(
            &format!("{method}-steps"),
            ty,
            unfolded.into_record(),
            stated,
        )
    }

    fn by_induction(&mut self, stem: &str) -> Result<Term, Error> {
        let (leader, mut term) = (self.ring.leader, self.of_trait(stem));
        for part in ["leaves", "ring", "recursive"] {
            term = term.apply(self.of_type(leader, part)?);
        }

        let witness = self.derive_of(leader.id())?;
        let (item, mut at) = (
            witness.as_impl().ok_or(Error::NeedsModel)?.item(),
            witness.arguments(),
        );
        at.levels = self.terms.scope.own().levels.clone();
        let each = self
            .terms
            .cite(Library::Contracts, item, "each", &at, Selection::Plain)?;
        let position = self.ring.position(self.ty.id()).ok_or(Error::NeedsModel)?;
        Ok(term.apply(Term::Number(position as u64)).apply(each))
    }

    fn with_positions(&self, term: Term) -> Term {
        let Some(count) = self.positions else {
            return term;
        };
        let mut positions = Vec::new();
        for position in 0..count {
            positions.push(Term::Number(position as u64));
        }
        term.apply(list(positions))
    }

    fn layer(&mut self) -> Result<Term, Error> {
        self.of_type(self.ty, "Layer")
    }

    /// A definition of one of the ring's members.
    fn of_type(&mut self, member: DataRef<'a>, part: &str) -> Result<Term, Error> {
        let at = self.whole.arguments();
        self.terms.cite(
            Library::Contracts,
            member.item(),
            part,
            &at,
            Selection::Types,
        )
    }

    fn values(&mut self) -> Result<Term, Error> {
        self.terms.value_type(&self.whole)
    }

    fn word(&self, name: &str) -> Term {
        Term::global(&deriving_module(self.of), name)
    }

    fn of_trait(&self, stem: &str) -> Term {
        self.word(&format!("{stem}-{}", self.of.item().name()))
    }

    fn part(&mut self, name: &str) -> Result<Term, Error> {
        let own = self.terms.scope.own();
        self.terms.cite(
            Library::Contracts,
            self.written.item,
            name,
            &own,
            Selection::Plain,
        )
    }

    fn define_part(
        &mut self,
        name: &str,
        ty: Term,
        body: Term,
        stated: &mut Stated,
    ) -> Result<(), Error> {
        let binders = self.terms.bind(Selection::Plain, 0)?;
        self.written
            .define(stated, Library::Contracts, name, binders, ty, body);
        Ok(())
    }
}
