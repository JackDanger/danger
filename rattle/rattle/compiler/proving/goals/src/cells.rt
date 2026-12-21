// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statics that hold a cell, and that their author doesn't describe. `logic/typing/src/Cells.antt` has the rules.

use crate::uses::{of_type, tuple_arity};
use crate::{Declared, Library, Plan, Use, Uses, mentions};
use antt::Term;
use base::ItemId;
use mir::{Constant, Declaration, PackedDeclaration};
use quote::{quote_id, quote_index};
use statements::{Binding, Error, Named, Terms, Value, list, logic};
use types::{Item, ItemKind, ItemRef, Items, KindRef, LangItem, ProofView, TypeRef};

/// An item of `RattleGlue.Cells`.
pub fn of_cells(name: &str) -> Term {
    quote::cite("RattleGlue", "Cells", name)
}

fn of_first_values(name: &str) -> Term {
    quote::cite("RattleGlue", "FirstValues", name)
}

/// Only a static's MIR shows a cell in a private field.
pub(crate) fn has_a_cell(items: &Items, mir: &PackedDeclaration) -> bool {
    let (Declaration::Static(it), Some(cell)) = (mir.get(), items.lang(LangItem::UnsafeCell)) else {
        return false;
    };

    let mut found = Vec::new();
    mentions::in_static(it, &mut found);
    found.contains(&cell)
}

/// Whether a constant has a part whose type is one of the marked terms.
fn has_value_of(whole: Constant<'_>, marked: &[bool]) -> bool {
    for part in whole.parts() {
        if let Constant::Aggregate(mir::Ty::Term(index), ..) = part
            && matches!(marked.get(index as usize), Some(true))
        {
            return true;
        }
    }
    false
}

fn points_to_data(mir: &PackedDeclaration) -> bool {
    let Declaration::Static(mir::Static { initial, .. }) = mir.get() else {
        return false;
    };
    for part in initial.parts() {
        if let Constant::Static(..) | Constant::Table(_) = part {
            return true;
        }
    }
    false
}

/// The `longest` of the logic's `WithCells`. Every repeat is written out, unless that takes too many scalars.
pub fn longest_written_out(mir: &PackedDeclaration) -> u64 {
    let most = limits::MAX_PROVED_SCALARS as u64;
    let Declaration::Static(mir::Static { initial, .. }) = mir.get() else {
        return most;
    };

    // Each part comes with how many copies of it there are.
    let mut pending = vec![(initial, 1u64)];
    let mut scalars = 0u64;
    let mut longest_listed = 0u64;
    while let Some((part, copies)) = pending.pop() {
        match part {
            Constant::Aggregate(_, _, fields) if fields.len() > 0 => {
                longest_listed = longest_listed.max(fields.len() as u64);
                for field in fields {
                    pending.push((field, copies));
                }
            }
            Constant::Repeat(_, count, element) => pending.push((
                element.get(),
                copies.saturating_mul(count),
            )),
            _ => scalars = scalars.saturating_add(copies),
        }
    }
    if scalars > most { longest_listed } else { most }
}

impl<'a> Plan<'a> {
    /// Whether it is a written static whose first value has a cell.
    pub(crate) fn holds_a_cell(&self, id: ItemId, mir: &PackedDeclaration) -> bool {
        has_a_cell(self.items(), mir) && self.written_static(id).is_some()
    }

    /// Whether it is one that no reader can follow, as with a `Vec`. It starts as if it had a cell.
    pub(crate) fn needs_a_law(&self, id: ItemId, mir: &PackedDeclaration) -> bool {
        self.has_a_part_with_a_law(id, mir) && !points_to_data(mir)
    }

    /// Whether it is read-only just because it holds a reference, for which there is no law.
    pub fn lacks_a_law(&self, id: ItemId) -> bool {
        self.is_own(id)
            && matches!(self.read_only(id), Some(it) if self.has_a_part_with_a_law(id, it.mir()))
    }

    fn has_a_part_with_a_law(&self, id: ItemId, mir: &PackedDeclaration) -> bool {
        let Declaration::Static(mir::Static { terms, initial, .. }) = mir.get() else {
            return false;
        };
        // Another crate borrows one with a value as read-only.
        if self.written_static(id).is_none() || self.valued.contains(&id) {
            return false;
        }

        let mut have_laws = Vec::new();
        for term in terms {
            have_laws.push(match term {
                mir::Term::Named(ty, _) => self.has_foreign_law(ty),
                _ => false,
            });
        }
        have_laws.contains(&true) && has_value_of(initial, &have_laws)
    }

    fn written_static(&self, id: ItemId) -> Option<(ItemRef<'a>, TypeRef<'a>)> {
        let item = self.closed().find(id)?;
        match item.kind() {
            KindRef::Static(ty) => Some((item, ty)),
            _ => None,
        }
    }

    /// The logic's `WithCells`.
    pub fn cells(&self, declared: &Declared) -> Term {
        Library::Goals.cite(self.krate(), &format!("{}-cells", declared.name()))
    }

    /// Its definition, if the static has one.
    pub fn define_cells(&self, declared: &Declared) -> Result<Option<Term>, Error> {
        let Some((item, ty)) = self.written_static(declared.id()) else {
            return Ok(None);
        };
        let Some(mir) = self.mir_with_cells(declared.id()) else {
            return Ok(None);
        };
        let (mut terms, ty) = evaluated(item, ty)?;
        let name = Term::project(terms.source(&ty)?, "name");
        let fields = Named::new()
            .with("mir", declared.mir())
            .with("type", under_declarations(name))
            .with("laws", self.laws_among(self.static_uses(declared.id())))
            .with(
                "hidden",
                under_declarations(self.hidden_in(&mut terms, vec![ty])),
            )
            .with("depth", self.law_depth())
            .with("longest", Term::Number(longest_written_out(mir)));
        Ok(Some(fields.into_record()))
    }

    /// Just the `type` of that, for a static or a thread local of any crate.
    pub fn define_static_type(&self, id: ItemId) -> Result<Option<Term>, Error> {
        let Some(item) = self.closed().find(id) else {
            return Ok(None);
        };
        let (KindRef::Static(ty) | KindRef::ThreadLocal(ty)) = item.kind() else {
            return Ok(None);
        };
        let (mut terms, ty) = evaluated(item, ty)?;
        Ok(Some(under_declarations(Term::project(terms.source(&ty)?, "name"))))
    }

    /// A list with the `Law` of each type that these say the ownership of.
    pub(crate) fn laws_among(&self, uses: Uses) -> Term {
        let mut laws = Vec::new();
        for (it, owns) in uses {
            if let Use::Ownership(id) = it
                && let Some(values) = self.first_values(id)
            {
                laws.push(of_cells("law_for").apply(owns).apply(values));
            }
        }
        list(laws)
    }

    /// A struct takes two laws: its own, and the one for its fields.
    pub(crate) fn law_depth(&self) -> Term {
        Term::Number(self.unseen_nesting().saturating_mul(2))
    }

    /// The logic's `FirstValues`. For a type with an `impl Owns`, its crate's `specs/` may export one.
    fn first_values(&self, id: ItemId) -> Option<Term> {
        if let Some(arity) = tuple_arity(id) {
            let tuple = quote::cite("RattleDescriptions", "Tuple", "tuple_type");
            return Some(by_fields(tuple.apply(quote_id(id)).apply(quote_index(arity)), false));
        }

        if let Some(allows) = self.values().integers_of(id) {
            return Some(of_first_values("first_integers").apply(allows));
        }

        let item = self.items().find(id)?;
        Some(match item.kind() {
            ItemKind::Type(it) if it.proof_view() == ProofView::Custom => Term::OrElse(
                Box::new(statements::Library::Specs.cite(item.path(), "first_values")),
                Box::new(of_first_values("no_first_values")),
            ),
            _ if id == duration_id() => first_durations(item),
            _ => by_fields(
                of_type(item, "type"),
                self.summaries().of_type(id).is_some(),
            ),
        })
    }
}

pub fn duration_id() -> ItemId {
    ItemId::root("core").child("time").child("Duration")
}

/// This law computes the invariant, so a static's author owes nothing for it.
fn first_durations(item: &Item) -> Term {
    let invariant = Named::new()
        .with("is_normal", Term::Innermost(0))
        .into_record();
    let mut suffices = Named::new().with("lower", invariant).into_record();
    for name in ["is_below", "ends", "model", "arguments", "D"] {
        suffices = Term::lambda(name, suffices);
    }
    statements::Library::Specs
        .cite(item.path(), "first_law")
        .apply(of_type(item, "type").apply(logic("no_layout")))
        .apply(suffices)
}

fn by_fields(data_type: Term, has_invariant: bool) -> Term {
    let data_type = data_type.apply(logic("no_layout"));
    if has_invariant {
        return of_first_values("with_invariant").apply(data_type);
    }
    of_first_values("without_invariant")
        .apply(data_type)
        .apply(of_first_values("always"))
}

/// A static's type, with terms that go under `under_declarations`.
fn evaluated<'a>(item: ItemRef<'a>, ty: TypeRef<'a>) -> Result<(Terms<'a>, Value<'a>), Error> {
    let mut terms = Terms::new(item)?;
    terms.binding = Binding::Record(1);
    terms.declarations = 0;

    let own = terms.scope.own();
    let ty = terms.scope.evaluate(ty, &own)?;
    Ok((terms, ty))
}

/// `λ D. body`
fn under_declarations(body: Term) -> Term {
    let generics = Named::new().with("generics", statements::logic("no_generics"));
    Term::lambda("D", generics.into_lets(body))
}
