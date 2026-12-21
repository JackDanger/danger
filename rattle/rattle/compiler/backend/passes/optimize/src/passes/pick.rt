// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Turns a load at an index into a load for each index, so that the array's storage can be promoted.

mod survey;

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use place_of };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use
    HasTypes, IsTypedDraft, PlaceIn, StaysTyped, keeps_terms, reads_in
};
ghost { from Rattle.mir_optimizer.specs.Propagating.Facts use place_at };
ghost { from Rattle.mir_optimizer.specs.Propagating.Propagation use Propagates };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use IsScoped, PlaceNames, StaysScoped, below
};
ghost {
  from Rattle.mir_optimizer.specs.Steps.Picking use
    AreFields, IsChoice, IsCut, IsIndexed, at_key, picked_code, picking, picking_scope
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use IsTame, StaysTame };
ghost { from Rattle.mir_optimizer.specs.Terms use KeepsItems, Learns, count_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use Wrote };
ghost { from Rattle.mir_optimizer.specs.Traversal.Writing use Writes };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome };

use super::common::extend;
use super::propagate::{PlaceBuf, type_after};
use super::separate::OldLocals;
use crate::draft::Draft;
use crate::mapping::{Mapping, map_leaf};
use crate::table::Table;
use crate::terms::{Terms, array_length};
use crate::walk::{Nesting, Rewriter, TOP, rewrite};
use crate::writer::Writer;
use mir::{Body, List, Local, Operand, Place, Projection, Rvalue, Statement, Ty};
use std::collections::HashSet;
use std::mem::replace;
pub use survey::{has_pick_left, wanted};

const MOST_ELEMENTS: u32 = 8;

/// For all of a function's loads in one run of the pass.
const MOST_ARMS: u32 = 64;

/// `wanted` has the pointers of the storage whose loads change.
pub fn pick(body: Body<'_>, wanted: HashSet<Local>, draft: &mut Draft<'_>, out: &mut Writer)
    requires names { IsScoped (length draft.old.locals) (body_of body) }
    requires tame { IsTame 0 (body_of body) }
    requires typed { IsTypedDraft draft.old (body_of body) }
    ensures rest { draft.new ≡ record draft.old { terms = draft.new.terms } }
    ensures body {
        Learns draft.old.terms draft.new.terms λ c.
          Wrote out.old out.new
            (Propagates c draft.old.locals draft.old.locals (body_of body))
    }
    ensures items { KeepsItems draft.old.terms draft.new.terms }
    ensures scoped { StaysScoped out.old out.new (length draft.old.locals) }
    ensures tame { StaysTame out.old out.new 0 }
    ensures types { HasTypes draft.new }
    ensures typed { StaysTyped out.old out.new (count_of draft.new.terms) }
{
    let blank = draft.terms.blank();
    let mut picker = Picker {
        original: OldLocals::new(draft.locals.len()),
        types: &draft.locals,
        terms: replace(&mut draft.terms, blank),
        wanted,
        room: MOST_ARMS,
    };
    rewrite(body, TOP, &mut picker, out);
    draft.terms = picker.into_terms();
}

#[derive(Drop)]
pub struct Picker<'x, 'a> {
    original: OldLocals,
    types: &'x Table<Ty>,
    terms: Terms<'a>,
    wanted: HashSet<Local>,
    /// How many more arms it may write.
    room: u32,
}

/// A place's steps, around its index.
#[derive(Drop)]
pub struct Cut {
    pub before: Table<Projection>,
    index: Local,
    after: Table<Projection>,
}

#[derive(Drop)]
pub struct Choice {
    cut: Cut,
    /// The array's last index.
    last: u32,
}

impl<'x, 'a> Picker<'x, 'a> {
    fn into_terms(self) -> Terms<'a>
        ensures learns {
            Learns self.terms result λ _. self.original.has_refused ≡ false
        }
        ensures items { KeepsItems self.terms result }
    {
        let Picker {
            original,
            mut terms,
            ..
        } = self;
        terms.require(original.accepts());
        terms
    }
}

impl<'x, 'a> Rewriter for Picker<'x, 'a> {
    ghost rewriting = { picking };

    ghost table = { λ (it : Self). it.terms };

    ghost scoping = { picking_scope };

    ghost reading = { reads_in λ (it : Self). it.terms };

    ghost typing = { keeps_terms λ _ _. ⊤ };

    fn leaf(&mut self, leaf: Statement<'_>, _nesting: Nesting, out: &mut Writer) {
        let Some((target, place)) = as_load(&leaf, &self.wanted) else {
            return map_leaf(leaf, &mut self.original, out);
        };
        let Some(choice) = choose(&place, self.types, self.room, &mut self.terms) else {
            return map_leaf(leaf, &mut self.original, out);
        };
        self.room = self.room.saturating_sub(choice.last.saturating_add(1));
        write_picks(target, &place, &choice, out);
    }

    fn test(&mut self, test: Operand) -> Operand {
        self.original.operand(test)
    }

    fn storage(&mut self, pointer: Local, ty: Ty, _out: &mut Writer) -> (Local, Ty) {
        (pointer, ty)
    }

    fn refuse(&mut self) {
        self.terms.refuse();
    }
}

/// A load from wanted storage.
fn as_load<'b>(leaf: &Statement<'b>, wanted: &HashSet<Local>) -> Option<(Local, Place<'b>)>
    ensures {
        IfSome result λ it. statement_of leaf.now ≡ Syntax.assign it.0 (Syntax.load (place_of it.1))
    }
{
    let Statement::Assign(target, rvalue) = leaf else {
        return None;
    };
    let Rvalue::Load(place) = rvalue else {
        return None;
    };
    if !matches!(place.pointer, Operand::Copy(pointer) if wanted.contains(&pointer)) {
        return None;
    }
    let place = Place {
        pointer: place.pointer,
        ty: place.ty,
        projections: place.projections.clone(),
    };
    Some((*target, place))
}

fn choose(place: &Place<'_>, types: &Table<Ty>, room: u32, terms: &mut Terms<'_>) -> Option<Choice>
    requires names { PlaceNames (below (length types.now)) (place_of place.now) }
    requires typed { PlaceIn (count_of terms.old) (place_of place.now) }
    ensures cut { IfSome result λ it. IsCut place.now.projections it.cut }
    ensures index { IfSome result λ it. IsIndexed types.now it.cut }
    ensures learns { Learns terms.old terms.new λ c. IfSome result (IsChoice c place.now) }
    ensures items { KeepsItems terms.old terms.new }
{
    let cut = cut(place.projections.clone())?;
    let Ty::Usize = types.item(cut.index) else {
        return None;
    };
    let array = type_after(place.ty, List::new(cut.before.as_slice()), terms)?;
    let count = array_length(terms, array)?;
    if (count == 0) | (count > MOST_ELEMENTS) | (count > room) {
        return None;
    }
    let last = count - 1;
    Some(Choice { cut, last })
}

pub fn cut(mut steps: List<'_, Projection>) -> Option<Cut>
    ensures { IfSome result (IsCut steps) }
{
    let mut before = Table::new();
    'steps: while let Some(step) = steps.next() {
        if let Projection::Element(Operand::Copy(index)) = step {
            let after = fields(steps)?;
            return Some(Cut {
                before,
                index,
                after,
            });
        }
        before.push(step);
    }
    None
}

fn fields(mut steps: List<'_, Projection>) -> Option<Table<Projection>>
    ensures { IfSome result λ it. (it ≡ steps) × AreFields it }
{
    let mut all = Table::new();
    'steps: while let Some(step) = steps.next() {
        let Projection::Field(..) = step else {
            return None;
        };
        all.push(step);
    }
    Some(all)
}

/// The last element stands for every index past it.
fn write_picks(target: Local, place: &Place<'_>, choice: &Choice, out: &mut Writer)
    ensures { Writes out.old out.new (picked_code target place.now choice.now) }
{
    let mut arms = out.no_arms();
    for key in 0..choice.last {
        let outer = out.open();
        let element = element(place, &choice.cut, key);
        out.assign(target, Rvalue::Load(element.as_place()));
        out.close_arm(outer, &mut arms);
    }
    let last = element(place, &choice.cut, choice.last);
    let otherwise = Statement::Assign(target, Rvalue::Load(last.as_place()));
    out.write_match(choice.cut.index, arms, &otherwise);
}

pub fn element(place: &Place<'_>, cut: &Cut, key: u32) -> PlaceBuf
    ensures { place_at result ≡ at_key place.now cut.now key }
{
    let mut steps = Table::new();
    extend(&mut steps, &cut.before, 0);
    steps.push(Projection::Field(0, key));
    extend(&mut steps, &cut.after, 0);
    PlaceBuf {
        pointer: place.pointer,
        ty: place.ty,
        steps,
    }
}
