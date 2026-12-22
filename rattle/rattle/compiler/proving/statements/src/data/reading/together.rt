// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A recursive reader's equation, and the readers of a ring of several types, which are tied together.

use crate::data::phantoms::held_arguments;
use crate::data::rings::{is_of_alloc, reaching_each_other, rings};
use crate::data::values::{is_mutually_recursive, locals, own_types_reached};
use crate::data::{Data, is_among, is_recursive};
use crate::names::{Library, Named, apply_all, logic};
use crate::scope::Value;
use crate::stating::Stated;
use crate::{Error, Summaries};
use antt::Term;
use base::ItemId;
use types::{DataRef, Head, HeadRef, LangItem, Origin, ProofView, TypeRef};

fn of_readers(name: &str) -> Term {
    quote::cite("RattleGlue", "Reader", name)
}

pub(super) fn lemma(name: &str) -> Term {
    of_readers(name)
}

/// One of its definitions that takes what its reader does, which are this many variables.
fn reading(ty: DataRef<'_>, part: &str, depth: usize) -> Term {
    apply_all(
        Library::Contracts.cite(ty.item().path(), part),
        locals(0, depth),
    )
}

/// Notes the crate's generic types that this one passes a member of its ring to, directly or not.
pub(crate) fn note_carriers(summaries: &mut Summaries, ty: DataRef<'_>) {
    let (ring, mut pending) = (reaching_each_other(ty), vec![ty]);
    while let Some(holder) = pending.pop() {
        let mut parts = Vec::new();
        for (_, mut fields) in holder.variants() {
            parts.append(&mut fields);
        }

        while let Some(part) = parts.pop() {
            let carries = if holder.id() == ty.id() {
                holds_one_of(part, &ring)
            } else {
                holds_a_parameter(part)
            };
            if carries
                && let HeadRef::Named(it) = part.head_ref()
                && it.item().krate() == ty.item().krate()
                && !is_among(it, &ring)
                && is_read_by_fields(it)
                && summaries.carriers.insert(it.id())
            {
                pending.push(it);
            }
            parts.append(&mut held_arguments(part));
        }
    }
}

/// Whether its parameters are only inside types that are known to have `agrees`. A carrier can't do without
/// one, so it cites that of any other crate's type, and antt says if there is none.
pub(super) fn passes_agreement(summaries: &Summaries, ty: DataRef<'_>) -> bool {
    let is_carrier = summaries.carriers.contains(&ty.id());
    let (mut seen, mut pending) = (vec![ty], Vec::new());
    for (_, mut fields) in ty.variants() {
        pending.append(&mut fields);
    }

    while let Some(next) = pending.pop() {
        if !holds_a_parameter(next) {
            continue;
        }
        match next.head_ref() {
            HeadRef::Plain(Head::Parameter(_) | Head::Array) => {}
            HeadRef::Plain(Head::Tuple) if next.children().len() == 2 => {}
            HeadRef::Named(it) if is_known_to_agree(it) => {}
            HeadRef::Named(it) if is_carrier && it.item().krate() != ty.item().krate() => {}
            HeadRef::Named(it) if it.item().krate() == ty.item().krate() && is_read_by_fields(it) =>
                {
                    if !is_among(it, &seen) {
                        seen.push(it);
                        for (_, mut fields) in it.variants() {
                            pending.append(&mut fields);
                        }
                    }
                }
            _ => return false,
        }
        pending.append(&mut held_arguments(next));
    }
    is_read_by_fields(ty)
}

fn holds_a_parameter(ty: TypeRef<'_>) -> bool {
    let mut pending = vec![ty];
    while let Some(next) = pending.pop() {
        if matches!(next.head(), Head::Parameter(_)) {
            return true;
        }
        pending.append(&mut held_arguments(next));
    }
    false
}

fn holds_one_of<'a>(ty: TypeRef<'a>, ring: &[DataRef<'a>]) -> bool {
    let mut pending = vec![ty];
    while let Some(next) = pending.pop() {
        if matches!(next.head_ref(), HeadRef::Named(it) if is_among(it, ring)) {
            return true;
        }
        pending.append(&mut held_arguments(next));
    }
    false
}

/// `Block` holds the entries of a `BTreeMap`'s node.
fn is_known_to_agree(ty: DataRef<'_>) -> bool {
    ty.item().lang() == Some(LangItem::Option)
        || is_of_alloc(ty, "Box")
        || is_of_alloc(ty, "Slots")
        || is_of_alloc(ty, "Vec")
        || ty.item().krate() == "std" && matches!(ty.item().name(), "Arc" | "Block" | "Rc")
}

/// A recursive one has to be a struct with a model, whose `any` uses no reader.
fn is_read_by_fields(ty: DataRef<'_>) -> bool {
    ty.get().origin() == Origin::Written
        && ty.get().proof_view() != ProofView::Custom
        && ty.item().lang().is_none()
        && !ty.get().variants().is_empty()
        && (!is_recursive(ty) || ty.get().proof_view() == ProofView::Modeled && !ty.get().is_enum())
        && !is_mutually_recursive(ty, &own_types_reached(ty))
}

impl<'w, 'a> Data<'w, 'a> {
    pub(super) fn position_among_several(&self, id: ItemId) -> Option<Term> {
        if self.members.len() < 2 {
            return None;
        }
        let position = self.members.iter().position(|it| it.id() == id)?;
        Some(Term::Number(position as u64))
    }

    pub(super) fn position_of(&self, ty: &Value<'a>) -> Option<Term> {
        self.position_among_several(ty.as_data()?.id())
    }

    pub(super) fn is_tied(&self, ty: &Value<'a>) -> bool {
        matches!(ty.as_data(), Some(it) if is_among(it, &self.members))
    }

    pub(super) fn is_between(&self, ty: &Value<'a>) -> bool {
        matches!(ty.as_data(), Some(it) if is_among(it, &self.between))
    }

    pub(super) fn at_member(&self, ty: &Value<'a>, variable: Term) -> Term {
        match self.position_of(ty) {
            Some(position) => variable.apply(position),
            None => variable,
        }
    }

    /// A type that is tied to none leads itself.
    fn leader(&self) -> DataRef<'a> {
        match self.members.first() {
            Some(first) => *first,
            None => self.ty,
        }
    }

    fn all_values(&self) -> Term {
        let ring = Library::Contracts.cite(self.leader().item().path(), "ring");
        apply_all(ring, locals(1, self.type_slots().len()))
    }

    pub(super) fn all_readers(&self, depth: usize) -> Term {
        let each = reading(self.leader(), "ring-cases", depth);
        of_readers("mutually").apply(self.all_values()).apply(each)
    }

    /// The type of what `X-cases` reads its fields by.
    pub(super) fn inner_reader_type(&self) -> Term {
        if self.members.len() > 1 {
            return of_readers("Readers").apply(self.all_values());
        }
        let values = Library::Contracts.cite(self.leader().item().path(), "Value");
        logic("Reader").apply(apply_all(values, locals(1, self.type_slots().len())))
    }

    pub(super) fn reading_parts(&self) -> Term {
        if self.members.len() > 1 {
            return lemma("ReadsMembers").apply(self.all_values());
        }
        logic("ReadsParts")
    }

    /// `X-unfolds`, that the reader reads a variant's fields as any other type's does.
    pub(super) fn define_unfolding(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let (binders, ty) = (self.reader_binders()?.0, self.ty);
        let depth = binders.len();
        let own = |part: &str| reading(ty, part, depth);

        let (inner, proof) = match self.position_among_several(self.id()) {
            Some(position) => {
                self.define_shared(depth, stated)?;
                let proof = lemma("unfolds_together")
                    .apply(self.all_values())
                    .apply(reading(self.leader(), "ring-cases", depth))
                    .apply(reading(self.leader(), "ring-reads_parts", depth));
                (self.all_readers(depth), proof.apply(position))
            }
            None => {
                let parts = vec![own("any"), own("cases"), own("reads_parts")];
                (own("read"), apply_all(lemma("unfolds_alone"), parts))
            }
        };

        let claim = lemma("Unfolds")
            .apply(own("read"))
            .apply(own("cases").apply(inner));
        self.written.define(stated, Library::Contracts, "unfolds", binders, claim, proof);
        Ok(())
    }

    /// The leader gathers its members' `cases`, and their `reads_parts`.
    fn define_shared(&mut self, depth: usize, stated: &mut Stated) -> Result<(), Error> {
        if self.leader().id() != self.id() {
            return Ok(());
        }

        let (mut each, mut laws) = (Named::new().into_record(), Named::new().into_record());
        for member in self.members.iter().rev() {
            let one = Named::new()
                .with("fallback", reading(*member, "any", depth))
                .with("each", reading(*member, "cases", depth));
            each = Term::pair(one.into_record(), each);
            laws = Term::pair(reading(*member, "reads_parts", depth), laws);
        }

        let of_each = rings("Each")
            .apply(of_readers("Member").apply(self.all_values()))
            .apply(self.all_values());
        let all = reading(self.ty, "ring-cases", depth);
        let claim = apply_all(
            lemma("AllRead"),
            vec![self.all_values(), self.all_values(), all],
        );
        for (part, ty, body) in [
            ("ring-cases", of_each, each),
            ("ring-reads_parts", claim, laws),
        ] {
            let binders = self.reader_binders()?.0;
            self.written
                .define(stated, Library::Contracts, part, binders, ty, body);
        }
        Ok(())
    }
}
