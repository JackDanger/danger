// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The places that propagation puts together: their addresses, costs and types.

ghost { from Rattle.mir.specs.Meaning use operand_of, project, ty_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Propagating use AssignedIn };
ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use PlaceIn };
ghost { from Rattle.mir_optimizer.specs.Propagating.Facts use Has, HasPlace, place_at };
ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use StaysScoped };
ghost {
  from Rattle.mir_optimizer.specs.Terms use IsTypeBelow, KeepsItems, Learns, OpensWith, count_of
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Writing use Writes };
ghost { from Rattle.mir_optimizer.types use passes-propagate-facts-Fact as Fact_variants_ };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLanguage.Syntax use skip, ◌⨾◌ };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleMirOptimizer.Propagate use Composed, Facts, HasSize, IsPlaceOf };

use super::facts::{Fact, PlaceBuf};
use crate::passes::common::is_same_type;
use crate::table::Table;
use crate::terms::Terms;
use crate::writer::Writer;
use limits::MAX_COMPOSED_STEPS;
use mir::{List, Local, Operand, Projection, Rvalue, Ty};

pub fn address_of(target: Local, place: &PlaceBuf, out: &mut Writer) -> Fact
    ensures written {
        Writes out.old out.new
          (Syntax.assign target (Syntax.address_of (place_at place.now)) ⨾ skip)
    }
    ensures fact { result ≡ Fact_variants_.AddressOf place.now }
    ensures scope {
        (count : ℕ) → target < count → HasPlace count place.now → StaysScoped out.old out.new count
    }
    ensures typed {
        (count : ℕ) → PlaceIn count (place_at place.now) → AssignedIn count result out.old out.new
    }
{
    out.assign(target, Rvalue::AddressOf(place.as_place()));
    let mut own = PlaceBuf::new();
    own.set(place);
    Fact::AddressOf(own)
}

/// An unknown index costs something to apply again, so only the statement just after may do so.
pub fn is_cheap(steps: &Table<Projection>, more: usize, is_next: bool) -> bool {
    if more.saturating_add(steps.len() as usize) > MAX_COMPOSED_STEPS {
        return false;
    }
    for index in 0..steps.len() {
        let is_fixed = matches!(
            steps.item(index),
            Projection::Field(..) | Projection::Further(Operand::Constant(..))
        );
        if !is_fixed {
            return is_next;
        }
    }
    true
}

pub fn has_type(place: &PlaceBuf, ty: Ty, terms: &mut Terms<'_>) -> bool
    requires { IsTypeBelow (count_of terms.old) place.now.ty }
    ensures learns {
        Learns terms.old terms.new λ c. IsTrue result → IsPlaceOf c (place_at place.now) (ty_of ty)
    }
    ensures items { KeepsItems terms.old terms.new }
{
    match type_after(place.ty, List::new(place.steps.as_slice()), terms) {
        Some(reached) => is_same_type(reached, ty),
        None => false,
    }
}

/// Whether the place's first field or element has this type, and the place's address.
pub fn starts_with(place: &PlaceBuf, ty: Ty, terms: &mut Terms<'_>) -> bool
    requires { IsTypeBelow (count_of terms.old) place.now.ty }
    ensures learns {
        Learns terms.old terms.new λ c.
          IsTrue result
          → (outer : Syntax.Ty) × IsPlaceOf c (place_at place.now) outer
            × OpensWith c outer (ty_of ty)
    }
    ensures items { KeepsItems terms.old terms.new }
{
    match type_after(place.ty, List::new(place.steps.as_slice()), terms) {
        Some(reached) => terms.opens_with(reached, ty),
        None => false,
    }
}

/// The first element of the first row, if what the pointer points to is an array of such rows.
pub fn enter_row(pointer: Operand, whole: Ty, ty: Ty, place: &mut PlaceBuf, terms: &mut Terms<'_>)
    requires start { place_at place.old ≡ Syntax.deref (operand_of pointer) (ty_of ty) }
    requires typed { IsTypeBelow (count_of terms.old) whole }
    ensures learns {
        Learns terms.old terms.new λ c. (facts : Facts)
          → Composed c facts (Syntax.deref (operand_of pointer) (ty_of ty)) (place_at place.new)
    }
    ensures items { KeepsItems terms.old terms.new }
    ensures names {
        (count : ℕ) → Has count pointer × HasPlace count place.old → HasPlace count place.new
    }
    ensures typed {
        (count : ℕ)
        → IsTypeBelow count whole
        → PlaceIn count (place_at place.old)
        → PlaceIn count (place_at place.new)
    }
{
    let Some(row) = terms.element(whole) else {
        return;
    };
    if terms.opens_with(whole, row) & terms.opens_with(row, ty) {
        place.reset(pointer, whole);
        place.push(Projection::Field(0, 0));
        place.push(Projection::Field(0, 0));
    }
}

/// `None` for an unaligned place.
pub fn type_after(ty: Ty, mut steps: List<'_, Projection>, terms: &mut Terms<'_>) -> Option<Ty>
    requires { IsTypeBelow (count_of terms.old) ty }
    ensures learns {
        Learns terms.old terms.new λ c. IfSome result λ it. (p : Syntax.Place)
          → IsPlaceOf c p (ty_of ty)
          → IsPlaceOf c (project p steps) (ty_of it)
    }
    ensures items { KeepsItems terms.old terms.new }
    ensures has { IfSome result (IsTypeBelow (count_of terms.new)) }
{
    let mut reached = ty;
    'steps: while let Some(step) = steps.next() {
        let next = type_after_step(reached, step, terms)?;
        reached = next;
    }
    Some(reached)
}

fn type_after_step(ty: Ty, step: Projection, terms: &mut Terms<'_>) -> Option<Ty>
    requires { IsTypeBelow (count_of terms.old) ty }
    ensures learns {
        Learns terms.old terms.new λ c. IfSome result λ it. (p : Syntax.Place)
          → IsPlaceOf c p (ty_of ty)
          → IsPlaceOf c (project p [ step ]) (ty_of it)
    }
    ensures items { KeepsItems terms.old terms.new }
    ensures has { IfSome result (IsTypeBelow (count_of terms.new)) }
{
    match step {
        Projection::Field(variant, index) => terms.field(ty, variant, index),
        Projection::Element(_) => terms.element(ty),
        Projection::Further(_) => Some(ty),
        Projection::Unaligned => None,
    }
}

pub fn has_size(ty: Ty, bytes: u64, terms: &mut Terms<'_>) -> bool
    requires { IsTypeBelow (count_of terms.old) ty }
    ensures learns { Learns terms.old terms.new λ c. IsTrue result → HasSize c (ty_of ty) bytes }
    ensures items { KeepsItems terms.old terms.new }
{
    match terms.size(ty) {
        Some(size) => size.bytes == bytes,
        None => false,
    }
}
