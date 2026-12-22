// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Names an array's element at a known index, or its only one, as a field, which `promote` can follow.

ghost { from Rattle.mir.specs.Meaning use operand_of, place_of, project, ty_of };
ghost { from Rattle.mir.types use rvalue-Projection as Projection };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Propagating use
    AssignedIn, FactIn, FactsIn, IfFactsIn, Onward, ScratchIn, StateIn, ValueIn, ValuesIn
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use PlaceIn, StepIn };
ghost {
  from Rattle.mir_optimizer.specs.Propagating.Facts use Has, HasEach, HasNames, HasPlace, place_at
};
ghost {
  from Rattle.mir_optimizer.specs.Propagating.Knowledge use
    AreAsFar, Computed, IsFurther, IsLater, IsSized, Justifies, MovesOn, Stands, room, seen
};
ghost { from Rattle.mir_optimizer.specs.Promote.Reading use step_operands };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use IsAllowed, StaysScoped, StepsName, below
};
ghost { from Rattle.mir_optimizer.specs.Steps.Picking use IsFirstOf, IsOnlyOf };
ghost { from Rattle.mir_optimizer.specs.Terms use IsTypeBelow, KeepsItems, Learns, count_of };
ghost { from RattleDenotation.Context use Context };
ghost { from RattleLanguage.Proofs.Options use All };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleMirOptimizer.Propagate use Composed, Facts, step_mode };
ghost { from native.List use length };
ghost { from std.List use map };
ghost { from std.Path use ◌≡◌ };

use super::facts::{Fact, PlaceBuf};
use super::places::{has_size, type_after};
use super::rvalues::{Knowledge, Scratch, is_word, local_at};
use crate::passes::pick::{cut, element as element_at};
use crate::table::Table;
use crate::terms::{Terms, array_length, length_of};
use crate::writer::Writer;
use mir::{Intrinsic, List, Local, Operand, Place, Projection, Rvalue, Ty};

/// The specializer takes no field past this one.
const MAX_NAMED_ELEMENT: u64 = 0xffff;

impl Knowledge {
    /// The set of the steps, among the first 64, that are at a known index inside an array. The
    /// backends refuse a field past its end, which dead code may name.
    pub(super) fn steps_inside(&self, place: &Place<'_>, terms: &mut Terms<'_>) -> u64
        requires sized { IsSized self.now }
        requires names { StepsName (below (room self.now)) place.now.projections }
        requires typed { IsTypeBelow (count_of terms.old) place.now.ty }
        ensures learns { Learns terms.old terms.new λ _. ⊤ }
        ensures items { KeepsItems terms.old terms.new }
    {
        if !self.has_known_index(place.projections.clone()) {
            return 0;
        }
        let (mut steps, mut reached) = (place.projections.clone(), place.ty);
        let (mut inside, mut own) = (0, 1u64);
        'steps: while let Some(step) = steps.next() {
            if self.known_index(step) < array_length(terms, reached).unwrap_or(0) as u64 {
                inside |= own;
            }
            let Some(next) = terms.project(reached, step) else {
                return inside;
            };
            reached = next;
            own = own.wrapping_shl(1);
        }
        inside
    }

    /// Copies, stores and new aggregates take any constant, so that `promote` sees one that clears a
    /// storage, and a backend one that needs no code.
    pub(super) fn stored(&self, operand: Operand) -> Operand
        requires sized { IsSized self.now }
        requires names { Has (room self.now) operand }
        ensures learns { Stands (seen self.now) (operand_of operand) (operand_of result) }
        ensures names { Has (room self.now) result }
        ensures typed {
            IfFactsIn self.now.facts λ count. ValueIn count operand → ValueIn count result
        }
    {
        match self.facts.equal(operand) {
            Some(value) if matches!(value, Operand::Constant(..)) => value,
            _ => self.value(operand),
        }
    }

    /// Leaves in `scratch` the place that a pointer points to once it has moved.
    pub(super) fn moved(
        &self,
        further: (Local, Operand, Ty, bool),
        scratch: &mut Scratch,
        terms: &mut Terms<'_>,
    )
        requires sized { IsSized self.now }
        requires names { (further.0 < room self.now) × Has (room self.now) further.1 }
        requires typed {
            Onward terms.old λ count.
              StateIn count self.now scratch.old
              × ValueIn count further.1
              × IsTypeBelow count further.2
        }
        ensures learns {
            Learns terms.old terms.new
              λ c. MovesOn c (seen self.now) further (place_at scratch.new.place)
        }
        ensures items { KeepsItems terms.old terms.new }
        ensures names { HasPlace (room self.now) scratch.new.place }
        ensures typed { Onward terms.new λ count. ScratchIn count scratch.new }
    {
        if self.element_further(further, scratch, terms) {
            return;
        }
        self.start(Operand::Copy(further.0), further.2, 1, scratch, terms);
        scratch.place.push(Projection::Further(further.1));
    }

    /// Leaves in `scratch` the element that is a known distance past the one that the pointer
    /// points to, or says that it knows none. A step that may wrap names none.
    fn element_further(
        &self,
        further: (Local, Operand, Ty, bool),
        scratch: &mut Scratch,
        terms: &mut Terms<'_>,
    ) -> bool
        requires sized { IsSized self.now }
        requires names { further.0 < room self.now }
        requires typed {
            Onward terms.old
              λ count. StateIn count self.now scratch.old × IsTypeBelow count further.2
        }
        ensures learns {
            Learns terms.old terms.new
              λ c. IsTrue result → MovesOn c (seen self.now) further (place_at scratch.new.place)
        }
        ensures items { KeepsItems terms.old terms.new }
        ensures names { IsTrue result → HasPlace (room self.now) scratch.new.place }
        ensures typed { Onward terms.new λ count. ScratchIn count scratch.new }
    {
        if further.3 {
            return false;
        }
        let Some(reached) = self.pointee_type(Operand::Copy(further.0), further.1, terms) else {
            return false;
        };
        if self.moves_on(further, reached, scratch, terms) {
            return true;
        }
        let Some(inner) = terms.element(reached) else {
            return false;
        };
        if self.moves_on(further, inner, scratch, terms) {
            return true;
        }
        let Some(innermost) = terms.element(inner) else {
            return false;
        };
        self.moves_on(further, innermost, scratch, terms)
    }

    /// `None` too if the distance isn't known.
    fn pointee_type(&self, pointer: Operand, count: Operand, terms: &mut Terms<'_>) -> Option<Ty>
        requires sized { IsSized self.now }
        requires names { Has (room self.now) pointer }
        requires typed { FactsIn (count_of terms.old) self.now.facts }
        ensures learns { Learns terms.old terms.new λ _. ⊤ }
        ensures items { KeepsItems terms.old terms.new }
        ensures has { IfSome result (IsTypeBelow (count_of terms.new)) }
    {
        let Operand::Constant(..) = count else {
            return None;
        };
        match self.facts.pointee(pointer) {
            Some(base) => type_after(base.ty, List::new(base.steps.as_slice()), terms),
            None => Some(terms.uncovered(self.facts.storage(pointer)?)),
        }
    }

    fn moves_on(
        &self,
        further: (Local, Operand, Ty, bool),
        element: Ty,
        scratch: &mut Scratch,
        terms: &mut Terms<'_>,
    ) -> bool
        requires sized { IsSized self.now }
        requires exact { further.3 ≡ false }
        requires names { further.0 < room self.now }
        requires typed {
            Onward terms.old λ count.
              StateIn count self.now scratch.old
              × IsTypeBelow count further.2
              × IsTypeBelow count element
        }
        ensures learns {
            Learns terms.old terms.new
              λ c. IsTrue result → MovesOn c (seen self.now) further (place_at scratch.new.place)
        }
        ensures items { KeepsItems terms.old terms.new }
        ensures names { IsTrue result → HasPlace (room self.now) scratch.new.place }
        ensures typed { Onward terms.new λ count. ScratchIn count scratch.new }
    {
        let Some(more) = elements_in(further.1, further.2, element, terms) else {
            return false;
        };
        self.start(Operand::Copy(further.0), element, 1, scratch, terms);
        step_on(&mut scratch.place, element, more, terms)
    }

    pub(super) fn product(
        &self,
        count: Operand,
        factor: Operand,
        sized: (Ty, u64),
        wraps: bool,
        terms: &mut Terms<'_>,
    ) -> Fact
        requires names { Has (room self.now) count }
        requires typed { IsTypeBelow (count_of terms.old) sized.0 }
        ensures learns {
            Learns terms.old terms.new λ c.
              Justifies c
                (seen self.now)
                (Syntax.binary
                  (Syntax.mul (step_mode wraps))
                  Syntax.usize
                  (operand_of count)
                  (operand_of factor))
                result
        }
        ensures items { KeepsItems terms.old terms.new }
        ensures names { HasNames (room self.now) result }
        ensures typed {
            (limit : ℕ) → ValueIn limit count → IsTypeBelow limit sized.0 → FactIn limit result
        }
    {
        if !is_word(factor, sized.1) {
            return Fact::Unknown;
        }
        if has_size(sized.0, sized.1, terms) {
            Fact::Scaled(count, sized.0, wraps)
        } else {
            Fact::Unknown
        }
    }

    pub(super) fn as_further(&self, operands: &Table<Operand>) -> Option<(Local, Operand, Ty, bool)>
        requires sized { IsSized self.now }
        requires names { HasEach (room self.now) operands.now }
        requires count { length operands.now ≡ 2 }
        ensures learns { IfSome result (IsFurther (seen self.now) (map operand_of operands.now)) }
        ensures names { IfSome result λ it. (it.0 < room self.now) × Has (room self.now) it.1 }
        ensures typed {
            IfFactsIn self.now.facts
              λ count. IfSome result λ it. ValueIn count it.1 × IsTypeBelow count it.2
        }
    {
        let pointer = local_at(operands, 0)?;
        let further = self.facts.further(operands.item(1))?;
        if !further.3 && self.may_wait(pointer, further.1) {
            return None;
        }
        if further.0 == pointer {
            Some(further)
        } else {
            None
        }
    }

    /// Once its loop's turns are written out, a pointer may turn out to point into an array. Only
    /// the strict sum can then name the element.
    fn may_wait(&self, pointer: Local, count: Operand) -> bool
        requires sized { IsSized self.now }
        requires names { pointer < room self.now }
    {
        let pointer = Operand::Copy(pointer);
        matches!(count, Operand::Constant(..))
            && self.facts.pointee(pointer).is_none()
            && self.facts.storage(pointer).is_none()
    }

    fn has_known_index(&self, mut steps: List<'_, Projection>) -> bool
        requires sized { IsSized self.now }
        requires names { StepsName (below (room self.now)) steps }
    {
        'steps: while let Some(step) = steps.next() {
            if self.known_index(step) < u64::MAX {
                return true;
            }
        }
        false
    }

    /// The greatest number stands for any other step.
    fn known_index(&self, step: Projection) -> u64
        requires sized { IsSized self.now }
        requires names { All (IsAllowed (below (room self.now))) (step_operands step) }
    {
        let Projection::Element(index) = step else {
            return u64::MAX;
        };
        match self.value(index) {
            Operand::Constant(Ty::Usize, known) => known,
            _ => u64::MAX,
        }
    }
}

pub(super) fn repeat(
    known: &Knowledge,
    target: Local,
    ty: Ty,
    operands: List<'_, Operand>,
    out: &mut Writer,
) -> Fact
    requires sized { IsSized known.now }
    requires names { (target < room known.now) × HasEach (room known.now) operands }
    ensures learns {
        (terms : _)
        → Computed
            (seen known.now)
            terms terms out.old out.new target
            (Syntax.intrinsic (Syntax.Intrinsic.repeat (ty_of ty)) (map operand_of operands))
            result
    }
    ensures names { HasNames (room known.now) result }
    ensures scope { StaysScoped out.old out.new (room known.now) }
    ensures typed {
        IfFactsIn known.now.facts λ count.
          IsTypeBelow count ty × ValuesIn count operands
          → AssignedIn count result out.old out.new
    }
{
    let values = known.values(operands);
    out.assign(
        target,
        Rvalue::Intrinsic(Intrinsic::Repeat(ty), List::new(values.as_slice())),
    );
    Fact::Unknown
}

pub(super) fn transmute(
    known: &Knowledge,
    target: Local,
    from: Ty,
    to: Ty,
    operands: List<'_, Operand>,
    out: &mut Writer,
) -> Fact
    requires sized { IsSized known.now }
    requires names { (target < room known.now) × HasEach (room known.now) operands }
    ensures learns {
        (terms : _)
        → Computed
            (seen known.now)
            terms terms out.old out.new target
            (Syntax.intrinsic
              (Syntax.Intrinsic.transmute (ty_of from) (ty_of to))
              (map operand_of operands))
            result
    }
    ensures names { HasNames (room known.now) result }
    ensures scope { StaysScoped out.old out.new (room known.now) }
    ensures typed {
        IfFactsIn known.now.facts λ count.
          (IsTypeBelow count from × IsTypeBelow count to) × ValuesIn count operands
          → AssignedIn count result out.old out.new
    }
{
    let values = known.values(operands);
    out.assign(
        target,
        Rvalue::Intrinsic(Intrinsic::Transmute(from, to), List::new(values.as_slice())),
    );
    Fact::Unknown
}

/// An element at a known index is a field of the array.
pub(super) fn element<level l>(index: Operand, is_inside: bool) -> Projection
where
    l >= 1,
    logic l
    ensures composed {
        (c : Context) (facts : Facts) (p q : Syntax.Place)
        → Composed c facts p q
        → Composed c facts (Syntax.element_of p (operand_of index)) (project q [ result ])
    }
    ensures reads {
        (P : Syntax.Operand → Type 0) → P (operand_of index) → All P (step_operands result)
    }
    ensures typed { (count : ℕ) → StepIn count (Projection.Element index) → StepIn count result }
{
    match as_field(index, is_inside) {
        Some(field) => Projection::Field(0, field),
        None => Projection::Element(index),
    }
}

fn as_field(index: Operand, is_inside: bool) -> Option<u32>
    ensures { IfSome result λ it. operand_of index ≡ Syntax.constant Syntax.usize it }
{
    match index {
        Operand::Constant(Ty::Usize, known) if is_inside & (known <= MAX_NAMED_ELEMENT) => Some(
            known as u32,
        ),
        _ => None,
    }
}

/// An array of one element has no other index than 0.
pub(super) fn name_only_element(place: &mut PlaceBuf, terms: &mut Terms<'_>)
    requires { PlaceIn (count_of terms.old) (place_at place.old) }
    ensures learns {
        Learns terms.old terms.new λ c. (facts : Facts) (p : Syntax.Place)
          → Composed c facts p (place_at place.old)
          → Composed c facts p (place_at place.new)
    }
    ensures items { KeepsItems terms.old terms.new }
    ensures names { (count : ℕ) → HasPlace count place.old → HasPlace count place.new }
    ensures typed {
        (count : ℕ) → PlaceIn count (place_at place.old) → PlaceIn count (place_at place.new)
    }
{
    let Some(only) = only_element(&place.as_place(), terms) else {
        return;
    };
    place.set(&only);
}

fn only_element(place: &Place<'_>, terms: &mut Terms<'_>) -> Option<PlaceBuf>
    requires { PlaceIn (count_of terms.old) (place_of place.now) }
    ensures cut { IfSome result (IsFirstOf place.now) }
    ensures learns { Learns terms.old terms.new λ c. IfSome result (IsOnlyOf c place.now) }
    ensures items { KeepsItems terms.old terms.new }
{
    if !has_index(place.projections.clone()) {
        return None;
    }
    let cut = cut(place.projections.clone())?;
    let array = type_after(place.ty, List::new(cut.before.as_slice()), terms)?;
    if array_length(terms, array)? != 1 {
        return None;
    }
    Some(element_at(place, &cut, 0))
}

fn has_index(mut steps: List<'_, Projection>) -> bool {
    'steps: while let Some(step) = steps.next() {
        if let Projection::Element(Operand::Copy(_)) = step {
            return true;
        }
    }
    false
}

/// How many elements take as many bytes as `count` steps.
fn elements_in(count: Operand, step: Ty, element: Ty, terms: &mut Terms<'_>) -> Option<u64>
    requires { IsTypeBelow (count_of terms.old) step × IsTypeBelow (count_of terms.old) element }
    ensures learns { Learns terms.old terms.new λ c. IfSome result (AreAsFar c count step element) }
    ensures items { KeepsItems terms.old terms.new }
{
    let Operand::Constant(Ty::Usize, steps) = count else {
        return None;
    };
    let step_size = terms.size(step)?.bytes;
    let size = terms.size(element)?.bytes;
    let bytes = steps.checked_mul(step_size)?;
    let more = bytes.checked_div(size).unwrap_or(0);
    if more.checked_mul(size)? == bytes {
        Some(more)
    } else {
        None
    }
}

/// Moves a place that ends at an element on by `more` elements, or says that it can't.
fn step_on(place: &mut PlaceBuf, element: Ty, more: u64, terms: &mut Terms<'_>) -> bool
    requires { IsTypeBelow (count_of terms.old) place.old.ty }
    ensures learns {
        Learns terms.old terms.new
          λ c. IsTrue result → IsLater c element more (place_at place.old) (place_at place.new)
    }
    ensures items { KeepsItems terms.old terms.new }
    ensures names { (count : ℕ) → HasPlace count place.old → HasPlace count place.new }
    ensures typed {
        (count : ℕ) → PlaceIn count (place_at place.old) → PlaceIn count (place_at place.new)
    }
{
    let Some(first) = place.pop_field() else {
        return false;
    };
    let Some(index) = index_past(place, element, first, more, terms) else {
        return false;
    };
    place.push(Projection::Field(0, index));
    true
}

fn index_past(
    place: &PlaceBuf,
    element: Ty,
    first: u32,
    more: u64,
    terms: &mut Terms<'_>,
) -> Option<u32>
    requires { IsTypeBelow (count_of terms.old) place.now.ty }
    ensures learns {
        Learns terms.old terms.new λ c. IfSome result λ index.
          let whole = place_at place.now in
          IsLater c element more (Syntax.field_of whole 0 first) (Syntax.field_of whole 0 index)
    }
    ensures items { KeepsItems terms.old terms.new }
{
    let array = type_after(place.ty, List::new(place.steps.as_slice()), terms)?;
    let total = length_of(terms, array, element)?;
    let index = more.checked_add(first as u64)?;
    if (index < total as u64) & (index <= MAX_NAMED_ELEMENT) {
        Some(index as u32)
    } else {
        None
    }
}
