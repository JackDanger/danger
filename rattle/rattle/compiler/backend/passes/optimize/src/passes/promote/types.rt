// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What promotion needs to know of types.

ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost {
  from Rattle.mir_optimizer.specs.Promote.Plans use
    AFieldNeedsBytes, HasFieldCount, HasLayout, IsBlank, IsTagged
};
ghost { from Rattle.mir_optimizer.specs.Promote.Searching use Finds, OneNeedsBytes, searching };
ghost {
  from Rattle.mir_optimizer.specs.Terms use IsTypeBelow, KeepsItems, Knows, Learns, count_of
};
ghost { from Rattle.stack.specs.Machine use lifted };
ghost { from Rattle.stack.specs.Pieces use Ends, in_pieces };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { use RattlePlans.Code };
ghost { from RattlePlans.Plan use IsArray, IsEnum, NeedsBytes };

use crate::terms::{Terms, array_length, is_maybe_uninit, is_vector};
use limits::MAX_PROMOTED_BYTES;
use mir::Ty;
use stack::{Machine, Step};

/// Whether fresh storage holds the constant of this type whose bits are zero.
pub fn is_blank(ty: Ty, terms: &Terms<'_>) -> bool
    requires { IsTypeBelow (count_of terms.now) ty }
    ensures { Knows terms.now λ c. IsTrue result → IsBlank c ty }
{
    match ty {
        Ty::Unit => true,
        _ => is_maybe_uninit(terms, ty),
    }
}

pub fn is_array(ty: Ty, terms: &Terms<'_>) -> bool
    requires { IsTypeBelow (count_of terms.now) ty }
    ensures { Knows terms.now λ c. IsTrue result → (count : ℕ) × IsArray c (ty_of ty) count }
{
    match array_length(terms, ty) {
        Some(_count) => true,
        None => false,
    }
}

/// Whether a load from fresh storage is sure to fault. A struct's fields share the fuel.
pub fn needs_bytes(ty: Ty, fuel: u32, terms: &mut Terms<'_>) -> bool
    requires { IsTypeBelow (count_of terms.old) ty }
    ensures learns { Learns terms.old terms.new λ c. IsTrue result → NeedsBytes c (ty_of ty) }
    ensures items { KeepsItems terms.old terms.new }
{
    stack::run(terms, Search { ty, fuel })
}

#[derive(Clone, Copy)]
pub struct Search {
    pub ty: Ty,
    pub fuel: u32,
}

/// A struct's fields, from `next` on. Each gets a share of the fuel.
#[derive(Clone, Copy)]
pub struct Fields {
    pub ty: Ty,
    pub count: u32,
    pub next: u32,
    pub share: u32,
}

type Next = Step<Search, Fields, bool>;

impl<'a> Machine<Search> for Terms<'a> {
    type Frame = Fields;

    type Value = bool;

    ghost contract = { lifted (in_pieces searching) };

    fn start(&mut self, task: Search) -> Next {
        search_type(task, self)
    }

    fn resume(&mut self, frame: Fields, value: bool) -> Next {
        if value {
            return Step::Done(true);
        }
        search_next_field(frame, self)
    }
}

fn search_type(search: Search, terms: &mut Terms<'_>) -> Next
    requires { IsTypeBelow (count_of terms.old) search.ty }
    ensures { Ends searching (searching.Post terms.old search) terms.new result }
{
    let Some(count) = terms.variant_count(search.ty) else {
        if is_vector(terms, search.ty) {
            return Step::Done(true);
        }
        return Step::Done(has_digits(search.ty));
    };
    if count == 0 {
        return Step::Done(true);
    }
    if count == 1 {
        return search_fields(search, terms);
    }
    Step::Done(has_tag(search.ty, terms))
}

fn search_fields(search: Search, terms: &mut Terms<'_>) -> Next
    requires { IsTypeBelow (count_of terms.old) search.ty }
    ensures { Ends searching (Finds terms.old λ c. AFieldNeedsBytes c search.ty) terms.new result }
{
    if search.fuel == 0 {
        return Step::Done(false);
    }

    let Some(count) = field_count(search.ty, 0, terms) else {
        return Step::Done(false);
    };
    let next = first_searched(search.ty, count, terms);
    let searched = count.saturating_sub(next);
    let fields = Fields {
        ty: search.ty,
        count,
        next,
        share: search.fuel.checked_div(searched).unwrap_or(0),
    };
    search_next_field(fields, terms)
}

/// An array's elements are alike, so the last answers for all.
fn first_searched(ty: Ty, count: u32, terms: &Terms<'_>) -> u32
    requires { IsTypeBelow (count_of terms.now) ty }
{
    match array_length(terms, ty) {
        Some(_) => count.saturating_sub(1),
        None => 0,
    }
}

fn search_next_field(fields: Fields, terms: &mut Terms<'_>) -> Next
    requires { IsTypeBelow (count_of terms.old) fields.ty }
    ensures { Ends searching (Finds terms.old (OneNeedsBytes fields)) terms.new result }
{
    if fields.next >= fields.count {
        return Step::Done(false);
    }
    let Some(field) = terms.field(fields.ty, 0, fields.next) else {
        return Step::Done(false);
    };
    let search = Search {
        ty: field,
        fuel: fields.share,
    };
    let others = Fields {
        next: fields.next + 1,
        ..fields
    };
    Step::Call(search, others)
}

fn has_digits(ty: Ty) -> bool
    ensures { result ≡ Code.has_digits (ty_of ty) }
{
    match ty {
        Ty::Unit => false,
        Ty::Term(_) => false,
        _ => true,
    }
}

fn has_tag(ty: Ty, terms: &mut Terms<'_>) -> bool
    requires { IsTypeBelow (count_of terms.old) ty }
    ensures learns { Learns terms.old terms.new λ c. IsTrue result → IsTagged c ty }
    ensures items { KeepsItems terms.old terms.new }
{
    match terms.size(ty) {
        Some(size) => size.has_tag,
        None => false,
    }
}

/// Whether the type has several variants, and fresh storage has none of them.
pub fn is_enum(ty: Ty, terms: &mut Terms<'_>) -> bool
    requires { IsTypeBelow (count_of terms.old) ty }
    ensures learns { Learns terms.old terms.new λ c. IsTrue result → IsEnum c (ty_of ty) }
    ensures items { KeepsItems terms.old terms.new }
{
    let Some(count) = terms.variant_count(ty) else {
        return false;
    };
    if count <= 1 {
        return false;
    }
    has_tag(ty, terms)
}

pub fn is_small(ty: Ty, terms: &mut Terms<'_>) -> bool
    requires { IsTypeBelow (count_of terms.old) ty }
    ensures learns { Learns terms.old terms.new λ c. IsTrue result → HasLayout c ty }
    ensures items { KeepsItems terms.old terms.new }
{
    let Some(size) = terms.size(ty) else {
        return false;
    };
    size.bytes <= MAX_PROMOTED_BYTES
}

/// `None` unless the type has this variant.
pub fn field_count(ty: Ty, variant: u32, terms: &Terms<'_>) -> Option<u32>
    requires { IsTypeBelow (count_of terms.now) ty }
    ensures { Knows terms.now λ c. IfSome result (HasFieldCount c ty variant) }
{
    let fields = terms.fields(ty, variant)?;
    Some(fields.len())
}
