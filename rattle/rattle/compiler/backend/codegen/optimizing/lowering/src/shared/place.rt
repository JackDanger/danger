// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Places whose layout is in a table.

ghost { from Rattle.limits.specs.TheConstants use MAX_TERMS };
ghost { from Rattle.recipes.specs.Slots use Asks };
ghost { from Rattle.to_mid.specs.Internal.Asking use AreMore };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Has, HasAddress, HasOpen, HasSoMany, IsSet as IsSet_, Knows, Makes, MakesAddress, Stays,
    greatest, named_by, named_by_place, named_by_step
};
ghost { from Rattle.to_mid.specs.Internal.Shared.Chains use is_open_in };
ghost { from Rattle.to_mid.specs.Internal.Shared.Tables.Paths use Follows, any_moves, moves };
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Tables.Places use
    FindsNeighbor, FindsOffset, FindsType, LoadsAsked, PointsAt, Skips
};
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Tables.Terms use
    FindsAddress, FindsRoot, FindsValue, LaysOut, Locates
};
ghost { from Rattle.to_mid.specs.Internal.Slots use word_for };
ghost { from Rattle.x64_backend.specs.Thunks use is_named_in, names_type };
ghost { from RattleIntegers.Integer use negsuc };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleTables.Requests use FieldPath, Request };

use super::{equals, open_term};
use crate::builder::{Builder, Word, word};
use crate::function::{Lowering, word_for};
use crate::place::address;
use crate::{Declined, generic};
use limits::MAX_TERMS;
use mid::{Addr, BinOp};
use mir::{Generics, List, Operand, Place, Projection, Term, TermIndex};
use tables::{Error, FIRST_OFFSET, INFO, SIZE, Slots};

/// A value in memory, and its type's table, which is laid out.
#[derive(Clone, Copy)]
pub struct Located {
    pub pointer: Word,
    pub table: Word,
    /// The function's own table.
    pub own: Word,
    pub term: TermIndex,
    /// Whether the type is known to be a struct or an enum.
    pub is_named: bool,
}

fn load_asked(out: &mut Builder, whole: Located, slot: Result<i32, Error>) -> Word
    requires { HasOpen out.old whole }
    ensures value {
        (slots : _) (path : FieldPath) (request : Request)
        → IfOk slot (Asks slots request)
        → LoadsAsked out.old out.new result whole slots path request
    }
    ensures exists { Makes out.old out.new result }
{
    match slot {
        Ok(offset) => out.load_word(whole.own, offset),
        Err(error) => out.decline(generic::reason_for(error)),
    }
}

/// Where a named type's table has the offset of a field of its first variant.
fn first_offset(index: u32) -> i32
    requires { index < MAX_TERMS }
    ensures { result ≡ negsuc (47 + 8 * index) }
{
    FIRST_OFFSET - 8 * index as i32
}

/// A path is a list of fields, each as a variant and a number.
pub(super) fn offset(
    out: &mut Builder,
    slots: &mut Slots,
    whole: Located,
    path: &[(u32, u32)],
) -> Word
    requires { HasOpen out.old whole }
    ensures value { FindsOffset out.old out.new result whole slots.new path.now }
    ensures more { AreMore slots.old slots.new }
    ensures exists { Makes out.old out.new result }
{
    if path.len() == 1 {
        let (variant, index) = path[0];
        if variant == 0 && index < MAX_TERMS && whole.is_named {
            return out.load_word(whole.table, first_offset(index));
        }
    }
    let slot = slots.offset(whole.term, path);
    load_asked(out, whole, slot)
}

fn type_at(out: &mut Builder, slots: &mut Slots, whole: Located, path: &[(u32, u32)]) -> Word
    requires { HasOpen out.old whole }
    ensures value { FindsType out.old out.new result whole slots.new path.now }
    ensures more { AreMore slots.old slots.new }
    ensures exists { Makes out.old out.new result }
{
    if path.is_empty() {
        return whole.table;
    }
    let slot = slots.field_type(whole.term, path);
    load_asked(out, whole, slot)
}

fn further(out: &mut Builder, pointer: Word, table: Word, count: Word) -> Word
    requires { Has out.old pointer × Has out.old table × Has out.old count }
    ensures value { FindsNeighbor out.old out.new result pointer table count }
    ensures exists { Makes out.old out.new result }
{
    let size = out.load_word(table, SIZE);
    let bytes = out.whole(BinOp::Mul, count, size);
    out.whole(BinOp::Add, pointer, bytes)
}

/// Goes past so many values of the type that the path leads to.
fn skip(
    out: &mut Builder,
    slots: &mut Slots,
    whole: Located,
    path: &[(u32, u32)],
    pointer: Word,
    count: Operand,
) -> Word
    requires { HasOpen out.old whole × Has out.old pointer × HasSoMany out.old (named_by count) }
    ensures value { Skips out.old out.new result whole slots.new path.now pointer (word_for count) }
    ensures more { AreMore slots.old slots.new }
    ensures exists { Makes out.old out.new result }
{
    let table = type_at(out, slots, whole, path);
    further(out, pointer, table, word_for(count))
}

/// Gives the place's address, and the path to its type. That takes each array's first element.
fn follow(
    out: &mut Builder,
    slots: &mut Slots,
    root: Located,
    mut projections: List<'_, Projection>,
) -> (Word, Vec<(u32, u32)>)
    requires { HasOpen out.old root × HasSoMany out.old (greatest named_by_step projections) }
    ensures value {
        Follows out.old out.new root slots.new projections result.1 result.0
    }
    ensures more { AreMore slots.old slots.new }
    ensures exists { Makes out.old out.new result.0 }
{
    let (mut pointer, mut path, mut moving) = (root.pointer, Vec::new(), 0);
    while let Some(projection) = projections.next() {
        match projection {
            Projection::Field(variant, index) => {
                path.push((variant, index));
                moving = path.len();
            }
            Projection::Element(index) => {
                path.push((0, 0));
                pointer = skip(out, slots, root, &path, pointer, index);
            }
            Projection::Further(count) => pointer = skip(out, slots, root, &path, pointer, count),
            Projection::Unaligned => {}
        }
    }

    if moving == 0 {
        return (pointer, path);
    }
    let distance = offset(out, slots, root, &path[..moving]);
    (out.whole(BinOp::Add, pointer, distance), path)
}

/// With `is_accessed`, the code aborts if the place's type has no layout, as MIR does.
pub(super) fn address<level l>(pass: &mut Lowering<'_>, place: Place<'_>, is_accessed: bool) -> Addr
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Knows pass.old (named_by_place place) }
    ensures value { FindsAddress pass.old pass.new place is_accessed result }
    ensures exists { Stays pass.old pass.new × HasAddress pass.new.out result }
{
    if let Some(root) = pass.layouts.shape(place.ty) {
        return match address::locate(&mut pass.out, pass.layouts, root, place) {
            Some(found) => found.0,
            None => address::nowhere(&mut pass.out, Declined::IllTyped),
        };
    }
    if is_accessed || needs_layout(place.projections.clone()) {
        let root = root_of(pass, &place);
        let (pointer, _) = follow(&mut pass.out, &mut pass.slots, root, place.projections);
        return point_at(&mut pass.out, pointer);
    }
    let pointer = pass.word(place.pointer);
    point_at(&mut pass.out, pointer)
}

fn point_at(out: &mut Builder, pointer: Word) -> Addr
    requires { Has out.old pointer }
    ensures value { PointsAt out.old out.new pointer result }
    ensures exists { MakesAddress out.old out.new result }
{
    address::at(out, pointer)
}

/// The place's address, and its type's table.
pub(super) fn locate<level l>(pass: &mut Lowering<'_>, place: Place<'_>) -> (Word, Word)
where
    l >= 1,
    logic l
    requires exist { IsSet_ pass.old × Knows pass.old (named_by_place place) }
    requires open { is_open_in pass.old.layouts.now place.ty ≡ true }
    ensures value { Locates pass.old pass.new place result.0 result.1 }
    ensures exists {
        Stays pass.old pass.new × Has pass.new.out result.0 × Has pass.new.out result.1
    }
{
    let root = root_of(pass, &place);
    let (pointer, path) = follow(&mut pass.out, &mut pass.slots, root, place.projections);
    (
        pointer,
        type_at(&mut pass.out, &mut pass.slots, root, &path),
    )
}

fn root_of<level l>(pass: &mut Lowering<'_>, place: &Place<'_>) -> Located
where
    l >= 1,
    logic l
    requires exist { IsSet_ pass.old × Knows pass.old (named_by_place place.now) }
    requires open { is_open_in pass.old.layouts.now place.now.ty ≡ true }
    ensures value { FindsRoot pass.old pass.new place.now result }
    ensures exists { Stays pass.old pass.new × HasOpen pass.new.out result }
{
    let Some(term) = open_term(pass.layouts, place.ty) else {
        unreachable!()
    };
    let start = pass.word(place.pointer);
    value_at(pass, start, term)
}

pub(super) fn value_at<level l>(pass: &mut Lowering<'_>, pointer: Word, term: TermIndex) -> Located
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Has pass.old.out pointer }
    ensures value { FindsValue pass.old pass.new pointer term result }
    ensures exists { Stays pass.old pass.new × HasOpen pass.new.out result }
{
    let is_named = is_named(pass.generics, term);
    let table = lay_out(pass, term);
    Located {
        pointer,
        table,
        own: word(generic::own_table(pass)),
        term,
        is_named,
    }
}

/// A local's type has a layout once the function has started. Any other is tested here.
pub(super) fn lay_out<level l>(pass: &mut Lowering<'_>, term: TermIndex) -> Word
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old }
    ensures value { LaysOut pass.old pass.new term result }
    ensures exists { Stays pass.old pass.new × Has pass.new.out result }
{
    if pass.slots.is_required(term) {
        return generic::term_table(pass, term);
    }
    let slot = pass.slots.layout(term);
    let table = generic::own_slot(pass, slot);
    let info = generic::load_slot(&mut pass.out, table, INFO);
    generic::overflow_if(&mut pass.out, equals(info, 0));
    table
}

fn is_named(generics: &Generics<'_>, term: TermIndex) -> bool
    ensures { result ≡ names_type generics.now term }
{
    if term < generics.parameter_count {
        return false;
    }
    is_named_at(generics.terms.clone(), term - generics.parameter_count)
}

fn is_named_at(terms: List<'_, Term<'_>>, index: u32) -> bool
    ensures { result ≡ is_named_in terms index }
{
    let mut ahead = index;
    for term in terms {
        if ahead == 0 {
            return is_named_term(term);
        }
        ahead -= 1;
    }
    false
}

fn is_named_term(term: Term<'_>) -> bool
    ensures { result ≡ is_named_in [ term ] 0 }
{
    matches!(term, Term::Named(..))
}

fn needs_layout(mut projections: List<'_, Projection>) -> bool
    ensures { result ≡ any_moves projections }
{
    while let Some(projection) = projections.next() {
        if moves(projection) {
            return true;
        }
    }
    false
}

fn moves(projection: Projection) -> bool
    ensures { result ≡ moves projection }
{
    !matches!(projection, Projection::Unaligned)
}
