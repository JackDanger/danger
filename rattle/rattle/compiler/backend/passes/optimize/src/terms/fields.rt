// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The fields and sizes of closed types.

ghost {
  from Rattle.layout.specs.Internal.Functions use IsCurrent, IsRightIn, StandsFor, answers_of
};
ghost { from Rattle.layout.specs.Internal.Memos use Includes };
ghost { from Rattle.layout.specs.Shape use bytes_of };
ghost { from Rattle.layout.specs.Soundness use AreSound };
ghost { from Rattle.layout.specs.Types.Shape use Shape };
ghost { from Rattle.mir.specs.Items use generics_of, type_definition_of };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.mir.types use ty-Ty as Ty };
ghost { from Rattle.mir_library.specs.Ordered use IsTypeInOrder };
ghost {
  from Rattle.mir_optimizer.specs.Terms use
    AreBelow, HasFields, HasOutline, HasSize, HasTerms, IsDefined, IsElement, IsField, IsProjected,
    IsTypeBelow, KeepsItems, Knows, Learns, OpensWith, count_of, value_of, with_terms
};
ghost { from Rattle.mir_optimizer.types use terms-node-Head as Head };
ghost { from RattleDenotation.Context use Context, concrete, type_layout };
ghost { from RattleLanguage.Options use is_some };
ghost { from RattleLanguage.Syntax use TypeDefinition as Definition, generic };
ghost { from RattleLanguage.Target use x86_64 };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleMirOptimizer.Propagate use IsPlainStruct, StartsWith };
ghost { from std.List use List as Items, map };
ghost { from std.Option use some };

use super::evaluate::first_of;
use super::fact::{Fact, Size};
use super::kinds::{array_length, inside_uninit, length_of};
use super::{Environment, Head, TermId, Terms, mix};
use crate::passes::common::is_same_type;
use crate::table::{Span, nth, try_u32};
use layout::{ItemMap, Kind, Layouts, ShapeId};
use mir::{Declaration, Generics, List, Projection, TermIndex, Ty, TypeDefinition};

impl<'a> Terms<'a> {
    /// `None` unless the type is a struct, an enum or an array, which has one.
    pub fn variant_count(&self, ty: Ty) -> Option<u32>
        requires { IsTypeBelow (count_of self.now) ty }
        ensures {
            Knows self.now λ c.
              IfSome result
                λ count. (it : Definition) × HasOutline c ty it × (count ≡ length it.variants)
        }
    {
        if let Some(_count) = array_length(self, ty) {
            return Some(1);
        }
        let found = definition(self, ty)?;
        try_u32(found.variants.len())
    }

    /// Where a variant's fields are among those of all the type's variants.
    pub fn fields(&self, ty: Ty, variant: u32) -> Option<Span>
        requires { IsTypeBelow (count_of self.now) ty }
        ensures ordered { IfSome result λ span. span.start ≤ span.end }
        ensures fields {
            Knows self.now λ c. IfSome result λ span.
              (it : Definition) × HasOutline c ty it
              × HasFields it.variants variant span.start span.end
        }
    {
        if let Some(end) = array_length(self, ty) {
            if variant > 0 {
                return None;
            }
            return Some(Span { start: 0, end });
        }
        let found = definition(self, ty)?;
        span_of(found.variants.clone(), variant)
    }

    /// How many variants of a struct or an enum have fields.
    pub fn payload_count(&self, ty: Ty) -> u32
        requires { IsTypeBelow (count_of self.now) ty }
    {
        let Some(found) = definition(self, ty) else {
            return 0;
        };
        let mut count = 0u32;
        for fields in found.variants.clone() {
            count = count.saturating_add((fields.len() > 0) as u32);
        }
        count
    }

    /// Whether a field's type is declared as more than a number or a pointer.
    pub fn has_compound_field(&self, ty: Ty) -> bool
        requires { IsTypeBelow (count_of self.now) ty }
    {
        let Some(found) = definition(self, ty) else {
            return false;
        };
        for fields in found.variants.clone() {
            for field in fields {
                if matches!(field, Ty::Term(_)) {
                    return true;
                }
            }
        }
        false
    }

    pub fn field(&mut self, ty: Ty, variant: u32, index: u32) -> Option<Ty>
        requires { IsTypeBelow (count_of self.old) ty }
        ensures learns { Learns self.old self.new λ c. IfSome result (IsField c ty variant index) }
        ensures items { KeepsItems self.old self.new }
        ensures has { IfSome result (IsTypeBelow (count_of self.new)) }
    {
        if let Some(_count) = array_length(self, ty) {
            return self.element(ty);
        }
        let term = named_term(self, ty)?;
        let key = !mix(mix(term as u64, variant as u64), index as u64);
        if let Some(found) = recall_field(self, key, term, variant, index) {
            return Some(found);
        }

        let field = find_field(self, term, variant, index)?;
        self.remember(key, Fact::Field(term, variant, index, field));
        Some(field)
    }

    /// Whether `outer` is a struct whose first field has the type `inner`, and is at its start.
    pub fn starts_with(&mut self, outer: Ty, inner: Ty) -> bool
        requires { IsTypeBelow (count_of self.old) outer }
        ensures learns {
            Learns self.old self.new λ c. IsTrue result → StartsWith c (ty_of outer) (ty_of inner)
        }
        ensures items { KeepsItems self.old self.new }
    {
        if is_same_type(outer, inner) || !is_plain_struct(self, outer) {
            return false;
        }
        let Some(first) = self.field(outer, 0, 0) else {
            return false;
        };
        is_same_type(first, inner) && self.has_layout(outer)
    }

    /// The type without the `MaybeUninit` that it may be in.
    pub fn uncovered(&self, ty: Ty) -> Ty
        requires { IsTypeBelow (count_of self.now) ty }
        ensures { IsTypeBelow (count_of self.now) result }
    {
        match inside_uninit(self, ty) {
            Some(inner) => inner,
            None => ty,
        }
    }

    /// Whether `outer` has a first field or element of the type `inner` at its own address.
    pub fn opens_with(&mut self, outer: Ty, inner: Ty) -> bool
        requires { IsTypeBelow (count_of self.old) outer }
        ensures learns {
            Learns self.old self.new λ c. IsTrue result → OpensWith c (ty_of outer) (ty_of inner)
        }
        ensures items { KeepsItems self.old self.new }
    {
        match length_of(self, outer, inner) {
            Some(count) if count > 0 => self.has_layout(outer),
            _ => self.starts_with(outer, inner),
        }
    }

    /// The type of an array's or a vector's elements.
    pub fn element(&self, ty: Ty) -> Option<Ty>
        requires { IsTypeBelow (count_of self.now) ty }
        ensures has { IfSome result (IsTypeBelow (count_of self.now)) }
        ensures element { Knows self.now λ c. IfSome result (IsElement c ty) }
    {
        let term = named_term(self, ty)?;
        let (head, arguments) = self.unpack(term);
        match head {
            Head::Array(_) => Some(self.to_ty(first_of(&arguments))),
            Head::Simd(_) => Some(self.to_ty(first_of(&arguments))),
            _ => None,
        }
    }

    /// The type of a place after one more step.
    pub fn project(&mut self, ty: Ty, projection: Projection) -> Option<Ty>
        requires { IsTypeBelow (count_of self.old) ty }
        ensures learns { Learns self.old self.new λ c. IfSome result (IsProjected c ty projection) }
        ensures items { KeepsItems self.old self.new }
        ensures has { IfSome result (IsTypeBelow (count_of self.new)) }
    {
        match projection {
            Projection::Further(_) => Some(ty),
            Projection::Unaligned => Some(ty),
            Projection::Element(_) => self.element(ty),
            Projection::Field(variant, index) => match self.element(ty) {
                Some(element) => Some(element),
                None => self.field(ty, variant, index),
            },
        }
    }

    /// `None` if the type has no layout.
    pub fn size(&mut self, ty: Ty) -> Option<Size>
        requires { IsTypeBelow (count_of self.old) ty }
        ensures learns { Learns self.old self.new λ c. IfSome result (HasSize c (ty_of ty)) }
        ensures items { KeepsItems self.old self.new }
    {
        let term = as_term(self, ty);
        term_size(self, term)
    }

    #[inline]
    pub fn has_layout(&mut self, ty: Ty) -> bool
        requires { IsTypeBelow (count_of self.old) ty }
        ensures learns {
            Learns self.old self.new λ c. IsTrue result → is_some (type_layout c (ty_of ty)) ≡ true
        }
        ensures items { KeepsItems self.old self.new }
    {
        match ty {
            Ty::Term(_) => self.size(ty).is_some(),
            _ => true,
        }
    }
}

/// It has a field, and asks nothing of its layout.
fn is_plain_struct(table: &Terms<'_>, ty: Ty) -> bool
    requires { IsTypeBelow (count_of table.now) ty }
    ensures {
        Knows table.now
          λ c. IsTrue result → (it : Definition) × IsDefined c ty it × IsPlainStruct it
    }
{
    let Some(found) = definition(table, ty) else {
        return false;
    };
    let mut variants = found.variants.clone();
    let Some(fields) = variants.next() else {
        return false;
    };
    let repr = &found.repr;
    (variants.len() == 0)
        & (fields.len() > 0)
        & (repr.orders.len() == 0)
        & (repr.discriminants.len() == 0)
        & repr.tag.is_none()
        & (repr.align == 1)
        & repr.valid.is_none()
}

/// `None` for a scalar.
pub(super) fn named_term(table: &Terms<'_>, ty: Ty) -> Option<TermId>
    requires { IsTypeBelow (count_of table.now) ty }
    ensures { IfSome result λ term. (ty ≡ Ty.Term term) × term < count_of table.now }
{
    match ty {
        Ty::Term(term) => Some(term),
        _ => None,
    }
}

fn as_term(table: &mut Terms<'_>, ty: Ty) -> TermId
    requires { IsTypeBelow (count_of table.old) ty }
    ensures learns { Learns table.old table.new λ c. value_of c result ≡ concrete c (ty_of ty) }
    ensures items { KeepsItems table.old table.new }
    ensures has { result < count_of table.new }
{
    match ty {
        Ty::Term(term) => term,
        _ => table.leaf(Head::Scalar(ty)),
    }
}

pub(super) fn term_size(table: &mut Terms<'_>, term: TermId) -> Option<Size>
    requires { term < count_of table.old }
    ensures learns { Learns table.old table.new λ c. IfSome result (HasSize c (generic term)) }
    ensures items { KeepsItems table.old table.new }
    ensures terms { table.new ≡ table.old }
{
    if let Some(found) = recall_size(table, term) {
        return Some(found);
    }

    let size = find_size(table, term)?;
    table.remember(term as u64, Fact::Size(term, size));
    Some(size)
}

fn recall_size(table: &Terms<'_>, term: TermId) -> Option<Size>
    ensures { Knows table.now λ c. IfSome result (HasSize c (generic term)) }
{
    let fact = table.recall(term as u64)?;
    let Fact::Size(own, size) = fact else {
        return None;
    };
    if own == term { Some(size) } else { None }
}

fn find_size(table: &mut Terms<'_>, term: TermId) -> Option<Size>
    requires { term < count_of table.old }
    ensures terms { table.new ≡ table.old }
    ensures size { Knows table.old λ c. IfSome result (HasSize c (generic term)) }
{
    let mut mentioned = table.take_spare();
    let index = table.mention(term, &mut mentioned);
    let size = table.lay_out(
        &Generics {
            parameter_count: 0,
            terms: mentioned.written().as_list(),
        },
        index,
    );
    table.keep_spare(mentioned);
    size
}

/// Whether one of the types holds more than a layout may visit.
pub fn holds_too_many(table: &mut Terms<'_>, types: &Environment) -> bool
    requires { AreBelow (count_of table.old) types.now }
    ensures { table.new ≡ table.old }
{
    for index in 0..types.len() {
        if is_too_large(table, types.item(index)) {
            return true;
        }
    }
    false
}

fn is_too_large(table: &mut Terms<'_>, term: TermId) -> bool
    requires { term < count_of table.old }
    ensures { table.new ≡ table.old }
{
    if !matches!(table.head(term), Head::Named(_)) || term_size(table, term).is_some() {
        return false;
    }
    table.forget_if_spent()
}

fn recall_field(table: &Terms<'_>, key: u64, term: TermId, variant: u32, index: u32) -> Option<Ty>
    ensures has { IfSome result (IsTypeBelow (count_of table.now)) }
    ensures field { Knows table.now λ c. IfSome result (IsField c (Ty.Term term) variant index) }
{
    let fact = table.recall(key)?;
    let Fact::Field(a, b, d, field) = fact else {
        return None;
    };
    if (a == term) & (b == variant) & (d == index) {
        Some(field)
    } else {
        None
    }
}

fn find_field(table: &mut Terms<'_>, term: TermId, variant: u32, index: u32) -> Option<Ty>
    requires { term < count_of table.old }
    ensures learns {
        Learns table.old table.new λ c. IfSome result (IsField c (Ty.Term term) variant index)
    }
    ensures items { KeepsItems table.old table.new }
    ensures has { IfSome result (IsTypeBelow (count_of table.new)) }
{
    let (head, arguments) = table.unpack(term);
    let found = named(table, head)?;
    let fields = nth(found.variants.clone(), variant)?;
    let written = nth(fields, index)?;

    let depth = table.max_type_depth();
    let values = table.values(&found.generics, &arguments, depth)?;
    let value = table.type_value(written, &values)?;
    Some(table.to_ty(value))
}

pub(super) fn definition<'a>(table: &Terms<'a>, ty: Ty) -> Option<TypeDefinition<'a>>
    requires { IsTypeBelow (count_of table.now) ty }
    ensures { Knows table.now λ c. IfSome result λ it. IsDefined c ty (type_definition_of it) }
{
    let term = named_term(table, ty)?;
    named(table, table.head(term))
}

fn named<'a>(table: &Terms<'a>, head: Head) -> Option<TypeDefinition<'a>>
    ensures declared {
        Knows table.now λ c. IfSome result λ it.
          (id : ℕ) × (head ≡ Head.Named id)
          × (c.declarations.types id ≡ some (type_definition_of it))
    }
    ensures in_order { IfSome result IsTypeInOrder }
{
    let Head::Named(id) = head else {
        return None;
    };
    let declared = table.declaration(id)?;
    match declared {
        Declaration::Type(found) => Some(found),
        _ => None,
    }
}

fn span_of<'b>(mut variants: List<'b, List<'b, Ty>>, variant: u32) -> Option<Span>
    ensures ordered { IfSome result λ span. span.start ≤ span.end }
    ensures fields {
        IfSome result λ span. HasFields (map (map ty_of) variants) variant span.start span.end
    }
{
    let (mut start, mut left) = (0u32, variant);
    while let Some(fields) = variants.next() {
        let end = start.checked_add(try_u32(fields.len())?)?;
        if left == 0 {
            return Some(Span { start, end });
        }
        start = end;
        left -= 1;
    }
    None
}

pub fn load_size<'a>(
    layouts: &mut Layouts<'a>,
    mut items: &'a ItemMap,
    generics: &Generics<'_>,
    index: TermIndex,
) -> Option<Size>
    ensures {
        (c : Context)
        → c.declarations.target ≡ x86_64
        → Includes c.declarations items.now
        → IsRightIn layouts.old c.declarations
        → IsRightIn layouts.new c.declarations
          × ((terms : Items ℕ)
              → HasTerms c (generics_of generics.now) [] terms
              → IfSome result (HasSize (with_terms c terms) (generic index)))
    }
{
    match layouts.load(generics, &mut items) {
        Ok(()) => size_in(layouts, index),
        Err(_) => None,
    }
}

fn size_in(layouts: &Layouts<'_>, index: TermIndex) -> Option<Size>
    ensures {
        (c : Context)
        → AreSound
            (answers_of layouts.now)
            c.declarations c.environment
            (StandsFor layouts.now c.declarations)
        → IfSome result (HasSize c (generic index))
    }
{
    let shape = layouts.shape(Ty::Term(index))?;
    let layout = layouts.layout(shape);
    Some(Size {
        bytes: layout.size(),
        align: layout.align(),
        has_tag: has_tag(layouts, shape),
    })
}

fn has_tag(layouts: &Layouts<'_>, shape: ShapeId) -> bool
    requires { IsCurrent layouts.now shape }
    ensures {
        IsTrue result
        → (it : Shape) × ((answers_of layouts.now).get shape ≡ Some it)
          × (0 < (bytes_of it.tag).size)
    }
{
    let Kind::Instance = layouts.kind(shape) else {
        return false;
    };
    layouts.known_shape(shape).tag().size() > 0
}
