// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What lowering asks of each place, found in one pass. A place's parent comes before it.

ghost {
  from Rattle.body.specs.Internal.Structuring use
    AreMarksBelow, PlacePasses, address_after, indexed_after, lang_of, mark_of, marks_of
};
ghost { from Rattle.body.specs.Ranges use EntryIn, HasPlace, HasVariable };
ghost { from Rattle.body.specs.Reading use read };
ghost {
  from Rattle.body.specs.Structure use holds_slice, is_in_memory, is_lang, is_whole, may_follow
};
ghost { from Rattle.types.specs.Internal.Viewing use seen };
ghost { from RattleLemmas.Options use IfSome, IsSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::place::Entry;
use crate::ranged::typing;
use crate::{Home, Place, Ranged, Step, Variable};
use base::ItemId;
use types::{Head, In, LangItem, View};

#[derive(Clone, Copy)]
pub(super) struct Mark {
    pub(super) has_address: bool,
    pub(super) is_readable: bool,
    pub(super) is_indexed: bool,
}

/// `None` if a place doesn't pass.
pub(super) fn mark_places(view: View<'_>, of: Ranged<'_>, types: bool) -> Option<Vec<Mark>>
    ensures marks { IfSome result λ it. it ≡ marks_of view of }
    ensures passes {
        IsSome result
        ↔ All
            (PlacePasses (seen view) (lang_of view) (read of) types)
            (read of).tables.places.entries
    }
{
    let count = of.places().len();
    let mut marks = Vec::with_capacity(count as usize);
    for index in 0..count {
        let place = Place::from_index(index);
        if !place_passes(view, of, types, of.places().entry(place)) {
            return None;
        }
        let mark = mark_next(view, of, marks.as_slice(), place);
        marks.push(mark);
    }
    Some(marks)
}

#[inline]
fn place_passes(view: View<'_>, of: Ranged<'_>, types: bool, entry: &Entry) -> bool
    requires { EntryIn (read of) entry.now }
    ensures {
        IsTrue result
        ↔ PlacePasses (seen view) (lang_of view) (read of) types entry.now
    }
{
    if types && !typing::is_typed_place(view, of, entry) {
        return false;
    }
    In::new(view, of.table(), of.generics()).has_term(entry.ty)
}

#[inline]
fn mark_next(view: View<'_>, of: Ranged<'_>, earlier: &[Mark], place: Place) -> Mark
    requires has { HasPlace (read of) place }
    requires earlier { AreMarksBelow view of place.field-0 earlier.now }
    ensures { result ≡ mark_of view of place }
{
    let entry = of.places().entry(place);
    let Some((parent, step)) = entry.from else {
        return Mark {
            has_address: is_in_memory(view, of, entry.root),
            is_readable: true,
            is_indexed: false,
        };
    };
    let above = earlier[parent.0 as usize];
    Mark {
        has_address: address_after(step, above.has_address),
        is_readable: may_follow(view, of, parent, above, step) & above.is_readable,
        is_indexed: indexed_after(step, above.is_indexed),
    }
}

#[inline]
fn address_after(step: Step, parent_has: bool) -> bool
    ensures { result ≡ address_after step parent_has }
{
    match step {
        Step::Field(_) | Step::Payload { .. } => parent_has,
        _ => true,
    }
}

#[inline]
fn indexed_after(step: Step, parent_is: bool) -> bool
    ensures { result ≡ indexed_after step parent_is }
{
    matches!(step, Step::Element(_)) || parent_is
}

#[inline]
fn may_follow(view: View<'_>, of: Ranged<'_>, parent: Place, mark: Mark, step: Step) -> bool
    requires has { HasPlace (read of) parent }
    requires mark { mark ≡ mark_of view of parent }
    ensures {
        result ≡ may_follow (seen view) (lang_of view) (read of) parent step
    }
{
    match step {
        Step::Deref => true,
        Step::Element(_) => {
            mark.has_address || is_whole(view, of, parent) && holds_slice(view, of, parent)
        }
        _ => mark.has_address || is_whole(view, of, parent),
    }
}

#[inline]
pub(super) fn is_in_memory(_view: View<'_>, of: Ranged<'_>, variable: Variable) -> bool
    requires { HasVariable (read of) variable }
    ensures {
        result ≡ is_in_memory (seen _view) (lang_of _view) (read of) variable
    }
{
    !matches!(of.declaration(variable).home, Home::InLocal)
}

#[inline]
pub(super) fn is_whole(_view: View<'_>, of: Ranged<'_>, place: Place) -> bool
    requires { HasPlace (read of) place }
    ensures { result ≡ is_whole (seen _view) (lang_of _view) (read of) place }
{
    of.places().split(place).is_none()
}

fn holds_slice(view: View<'_>, of: Ranged<'_>, place: Place) -> bool
    requires { HasPlace (read of) place }
    ensures { result ≡ holds_slice (seen view) (lang_of view) (read of) place }
{
    match of.table().head_at(of.places().ty(place)) {
        Head::Named(id) => {
            is_lang(view, of, LangItem::RefSlice, id) || is_lang(view, of, LangItem::MutSlice, id)
        }
        _ => false,
    }
}

fn is_lang(view: View<'_>, _of: Ranged<'_>, item: LangItem, id: ItemId) -> bool
    ensures { result ≡ is_lang (seen view) (lang_of view) (read _of) item id }
{
    matches!(view.lang(item), Some(its) if its == id)
}
