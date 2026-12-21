// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives each wanted local its part, as far as there is room.

ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use AreTyped };
ghost { from Rattle.mir_optimizer.specs.Locals.Keeping use IsPassedOver, OpenBelow };
ghost {
  from Rattle.mir_optimizer.specs.Locals.Splitting use
    AreBelow, AreFields, ArePartsIn, AreShapes, AreShapesIn, CanOpen, Fewer, Fits, HaveShapes,
    HaveVariants, IsRow, IsShapeOf, IsShaped, Planned, StayTyped, outlines, part_in, parts_in
};
ghost { from Rattle.mir_optimizer.specs.Terms use IsTypeBelow, KeepsItems, Learns, count_of };
ghost { from RattleDenotation.Context use Context };
ghost { from RattleLanguage.Proofs.Options use All };
ghost { from RattleLemmas.Options use IfSome, MatchOption };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_elem? as slice_get };
ghost { from std.Option use none, some };

use super::groups::has_payloads;
use super::part::Part;
use crate::passes::common::{extend, is_same_type};
use crate::table::{Table, at};
use crate::terms::Terms;
use limits::{MAX_NESTED_PARTS, MAX_SPLIT_FIELDS, MAX_SPLIT_VARIANTS, PARTS_OF_A_SWITCH};
use mir::{Local, Ty};

#[derive(Drop)]
pub struct Plan {
    /// Those of the locals that the function had.
    pub types: Table<Ty>,
    parts: Vec<Option<Part>>,
    pub first_temporary: Local,
}

/// The types of each variant's fields.
#[derive(Drop)]
pub struct Shape {
    ty: Ty,
    rows: Vec<Table<Ty>>,
}

/// A field that the body extracts.
#[derive(Clone, Copy)]
pub struct Opening {
    pub local: Local,
    pub variant: u32,
    pub index: u32,
}

impl Plan {
    pub fn new(
        wanted: &Table<bool>,
        most_bytes: u64,
        most_locals: u32,
        opened: &mut Table<Opening>,
        locals: &mut Table<Ty>,
        terms: &mut Terms<'_>,
    ) -> Self
        requires wanted { length wanted.now ≡ length locals.old }
        requires opened { OpenBelow (length locals.old) opened.old }
        requires typed { AreTyped (count_of terms.old) locals.old }
        ensures opens { All (CanOpen result.parts) opened.old }
        ensures types { result.types ≡ locals.old }
        ensures count { length result.parts ≡ length locals.old }
        ensures spares {
            (x : ℕ) → IsPassedOver wanted.now x → parts_in result.parts x ≡ none
        }
        ensures first { result.first_temporary ≡ length locals.new }
        ensures fits { Fits result.first_temporary result }
        ensures shaped { IsShaped result }
        ensures parts {
            Learns terms.old terms.new λ c. Planned c locals.old result.parts locals.new
        }
        ensures items { KeepsItems terms.old terms.new }
        ensures typed {
            ArePartsIn (count_of terms.new) result.parts
            × AreTyped (count_of terms.new) locals.new
        }
    {
        let mut types = Table::with_room(locals.len());
        extend(&mut types, locals, 0);
        let mut parts = Vec::with_capacity(types.len() as usize);
        let mut shapes = Vec::new();
        for local in 0..types.len() {
            let ty = types.item(local);
            let has_room = locals.len() < most_locals;
            let is_chosen = wanted.item(local) & has_room;
            let shape = shape_of(ty, is_chosen, most_bytes, &mut shapes, terms);
            add_part(&mut parts, shapes.as_slice(), ty, shape, locals);
        }
        drop_lacking(&mut parts, opened);
        Plan {
            types,
            parts,
            first_temporary: locals.len(),
        }
    }

    #[inline]
    pub fn part(&self, local: Local) -> Option<&Part>
        requires { local < length self.now.parts }
        ensures value {
            MatchOption result
              (parts_in self.now.parts local ≡ none)
              λ it. parts_in self.now.parts local ≡ some (part_in it.now)
        }
        ensures found {
            IfSome result λ it. slice_get self.now.parts local ≡ Some (Some it.now)
        }
    {
        match at(self.parts.as_slice(), local as usize) {
            Some(part) => Some(part),
            None => None,
        }
    }
}

fn add_part(
    parts: &mut Vec<Option<Part>>,
    shapes: &[Shape],
    ty: Ty,
    shape: Option<usize>,
    locals: &mut Table<Ty>,
)
    requires shape { IfSome shape (IsShapeOf shapes.now ty) }
    requires variants { HaveVariants shapes.now }
    ensures count { length parts.new ≡ length parts.old + 1 }
    ensures spares {
        (x : ℕ)
        → parts_in parts.old x ≡ none
        → (length parts.old ≡ x → shape ≡ None)
        → parts_in parts.new x ≡ none
    }
    ensures grows { length locals.old ≤ length locals.new }
    ensures scoped {
        AreBelow (length locals.old) parts.old → AreBelow (length locals.new) parts.new
    }
    ensures shaped {
        HaveShapes (outlines shapes.now) parts.old
        → HaveShapes (outlines shapes.now) parts.new
    }
    ensures planned {
        (c : Context) (types : _)
        → AreShapes c shapes.now
        → slice_get types (length parts.old) ≡ Some ty
        → Planned c types parts.old locals.old
        → Planned c types parts.new locals.new
    }
    ensures typed {
        (count : ℕ)
        → IsTypeBelow count ty
        → AreShapesIn count shapes.now
        → (ArePartsIn count parts.old → ArePartsIn count parts.new)
          × StayTyped locals.old locals.new count
    }
{
    let Some(index) = shape else {
        parts.push(None);
        return;
    };
    let part = Part::new(ty, index, at(shapes, index).rows.as_slice(), locals);
    parts.push(Some(part));
}

/// Code that never runs may extract a field that the type lacks, as after inlining a call through a
/// pointer, which has no signature. Such a local stays whole.
fn drop_lacking(parts: &mut Vec<Option<Part>>, opened: &mut Table<Opening>)
    requires { OpenBelow (length parts.old) opened.old }
    ensures count { length parts.new ≡ length parts.old }
    ensures fewer { Fewer parts.old parts.new }
    ensures scoped { (count : ℕ) → AreBelow count parts.old → AreBelow count parts.new }
    ensures shaped {
        (shapes : _) → HaveShapes shapes parts.old → HaveShapes shapes parts.new
    }
    ensures opens { All (CanOpen parts.new) opened.old }
    ensures typed {
        (count : ℕ) → ArePartsIn count parts.old → ArePartsIn count parts.new
    }
{
    while let Some(opening) = opened.pop() {
        drop_if_lacking(parts, opening);
    }
}

fn drop_if_lacking(parts: &mut Vec<Option<Part>>, opening: Opening)
    requires { opening.local < length parts.old }
    ensures count { length parts.new ≡ length parts.old }
    ensures fewer { Fewer parts.old parts.new }
    ensures scoped { (count : ℕ) → AreBelow count parts.old → AreBelow count parts.new }
    ensures shaped {
        (shapes : _) → HaveShapes shapes parts.old → HaveShapes shapes parts.new
    }
    ensures opens { CanOpen parts.new opening }
    ensures typed {
        (count : ℕ) → ArePartsIn count parts.old → ArePartsIn count parts.new
    }
{
    if !can_open(parts.as_slice(), opening) {
        parts[opening.local as usize] = None;
    }
}

fn can_open(parts: &[Option<Part>], opening: Opening) -> bool
    requires { opening.local < length parts.now }
    ensures { IsTrue result → CanOpen parts.now opening }
{
    match at(parts, opening.local as usize) {
        Some(part) => part.field(opening.variant, opening.index).is_some(),
        None => true,
    }
}

/// The shape's place in the list, which has each type once.
fn shape_of(
    ty: Ty,
    is_chosen: bool,
    most_bytes: u64,
    shapes: &mut Vec<Shape>,
    terms: &mut Terms<'_>,
) -> Option<usize>
    requires variants { HaveVariants shapes.old }
    requires typed { IsTypeBelow (count_of terms.old) ty }
    ensures variants { HaveVariants shapes.new }
    ensures spares { is_chosen ≡ false → result ≡ None }
    ensures found { IfSome result (IsShapeOf shapes.new ty) }
    ensures keeps {
        (parts : _)
        → HaveShapes (outlines shapes.old) parts
        → HaveShapes (outlines shapes.new) parts
    }
    ensures fields {
        Learns terms.old terms.new λ c. AreShapes c shapes.old → AreShapes c shapes.new
    }
    ensures items { KeepsItems terms.old terms.new }
    ensures typed {
        AreShapesIn (count_of terms.old) shapes.old
        → AreShapesIn (count_of terms.new) shapes.new
    }
{
    if !is_chosen {
        return None;
    }
    if let Some(known) = find_shape(shapes.as_slice(), ty) {
        return Some(known);
    }
    if is_larger(ty, most_bytes, terms) {
        return None;
    }
    let rows = field_types(ty, terms)?;
    let index = shapes.len();
    shapes.push(Shape { ty, rows });
    Some(index)
}

fn is_larger(ty: Ty, most_bytes: u64, terms: &mut Terms<'_>) -> bool
    requires { IsTypeBelow (count_of terms.old) ty }
    ensures learns { Learns terms.old terms.new λ _. ⊤ }
    ensures items { KeepsItems terms.old terms.new }
{
    matches!(terms.size(ty), Some(size) if size.bytes > most_bytes) || multiplies(ty, terms)
}

/// Each field gets its own parts, which later runs split again, so nested enums multiply them. The
/// heaviest field doesn't count, since it meets this test by itself.
fn multiplies(ty: Ty, terms: &mut Terms<'_>) -> bool
    requires { IsTypeBelow (count_of terms.old) ty }
    ensures learns { Learns terms.old terms.new λ _. ⊤ }
    ensures items { KeepsItems terms.old terms.new }
{
    if terms.variant_count(ty).unwrap_or(0) < 2 {
        return false;
    }
    let (mut fields, mut heaviest, mut others) = (Table::new(), 0u32, 0u32);
    add_fields(ty, &mut fields, terms);
    while let Some(field) = fields.pop() {
        let weight = weight_of(field, terms);
        others = others.saturating_add(weight.min(heaviest));
        heaviest = heaviest.max(weight);
        if others >= MAX_NESTED_PARTS {
            return true;
        }
    }
    false
}

/// Counts the parts at all depths, as far as the limit.
fn weight_of(ty: Ty, terms: &mut Terms<'_>) -> u32
    requires { IsTypeBelow (count_of terms.old) ty }
    ensures learns { Learns terms.old terms.new λ _. ⊤ }
    ensures items { KeepsItems terms.old terms.new }
{
    let (mut inside, mut weight) = (Table::new(), 0u32);
    inside.push(ty);
    for _turn in 0..MAX_NESTED_PARTS {
        let Some(next) = inside.pop() else {
            return weight;
        };
        let own = if has_payloads(next, terms) {
            PARTS_OF_A_SWITCH
        } else {
            1
        };
        weight = weight.saturating_add(own);
        add_fields(next, &mut inside, terms);
    }
    weight
}

fn add_fields(ty: Ty, inside: &mut Table<Ty>, terms: &mut Terms<'_>)
    requires ty { IsTypeBelow (count_of terms.old) ty }
    requires inside { AreTyped (count_of terms.old) inside.old }
    ensures learns { Learns terms.old terms.new λ _. ⊤ }
    ensures items { KeepsItems terms.old terms.new }
    ensures inside { AreTyped (count_of terms.new) inside.new }
{
    let Some(rows) = field_types(ty, terms) else {
        return;
    };
    for variant in 0..rows.len() {
        extend(inside, at(rows.as_slice(), variant), 0);
    }
}

fn find_shape(shapes: &[Shape], ty: Ty) -> Option<usize>
    ensures { IfSome result (IsShapeOf shapes.now ty) }
{
    for index in 0..shapes.len() {
        if is_same_type(at(shapes, index).ty, ty) {
            return Some(index);
        }
    }
    None
}

/// By variant. `None` unless the type is a small struct or enum.
fn field_types(ty: Ty, terms: &mut Terms<'_>) -> Option<Vec<Table<Ty>>>
    requires { IsTypeBelow (count_of terms.old) ty }
    ensures some { IfSome result λ it. 0 < length it }
    ensures fields { Learns terms.old terms.new λ c. IfSome result λ it. AreFields c ty it }
    ensures items { KeepsItems terms.old terms.new }
    ensures typed { IfSome result λ it. All (AreTyped (count_of terms.new)) it }
{
    let count = terms.variant_count(ty)?;
    if count == 0 {
        return None;
    }
    if !is_small(ty, count, terms) {
        return None;
    }

    let mut rows = Vec::new();
    for variant in 0..count {
        let _end = count;
        let row = variant_types(ty, variant, terms)?;
        rows.push(row);
    }
    Some(rows)
}

fn variant_types(ty: Ty, variant: u32, terms: &mut Terms<'_>) -> Option<Table<Ty>>
    requires { IsTypeBelow (count_of terms.old) ty }
    ensures learns { Learns terms.old terms.new λ c. IfSome result (IsRow c ty variant) }
    ensures items { KeepsItems terms.old terms.new }
    ensures typed { IfSome result (AreTyped (count_of terms.new)) }
{
    let span = terms.fields(ty, variant)?;
    let count = span.len();
    let mut row = Table::new();
    for index in 0..count {
        let _end = count;
        let field = terms.field(ty, variant, index)?;
        row.push(field);
    }
    Some(row)
}

fn is_small(ty: Ty, variant_count: u32, terms: &Terms<'_>) -> bool
    requires typed { IsTypeBelow (count_of terms.now) ty }
    requires count { 0 < variant_count }
{
    let last = terms.fields(ty, variant_count - 1);
    variant_count <= MAX_SPLIT_VARIANTS
        && matches!(last, Some(span) if span.end <= MAX_SPLIT_FIELDS)
}
