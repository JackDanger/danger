// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The fields and sizes of closed types.

ghost { from Rattle.layout.specs.Internal.Functions use Denotes, StandsFor };
ghost { from Rattle.limits.specs.TheConstants use MAX_EVALUATION_DEPTH };
ghost { from Rattle.specializer.specs.Internal.Terms.Meaning use is_type };
ghost { from Rattle.specializer.specs.Internal.Terms.Offsets use HasOffset };
ghost {
  from Rattle.specializer.specs.Internal.Terms.Shapes use
    HasNoShape, HasVariants, IsBoundedIf, IsElement, IsField, IsShapeOf, IsSized, ListsFields
};
ghost {
  from Rattle.specializer.specs.Internal.Terms.Steps use
    CanUse, HasKind, HasMore, HasTable, HasValue, IsTermIfFound, Leaves, Steps, StepsWhen
};
ghost {
  from Rattle.specializer.specs.Internal.Terms.Table use
    FitsIf, IsBounded, IsClosedFunction, IsTable, graph_of, no_index, value_of, within
};
ghost { from RattleLanguage.Layout use layout_of };
ghost { from RattleLanguage.Options use is_some };
ghost { use RattleLanguage.Types };
ghost { from RattleLanguage.Types use Declarations };
ghost { from RattleLemmas.Options use IfSome, MatchOption };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleTables.Table use IsIn };
ghost { from native.List use get_elem? as get_elem__ };
ghost { from std.Option use some };

mod handles;
mod laid;
mod looking;

use crate::library::Lent;
use crate::table::{NONE, Span, Table};
use crate::terms::{Kind, Node, TermId, Terms, evaluate, recipes};
use base::ItemId;
use handles::handle_for;
pub use laid::Found;
use laid::{Laid, Placed};
use layout::{Concrete, Item, Items, Layouts, ShapeId};
use limits::{CompilationConfig, MAX_EVALUATION_DEPTH, MAX_MEASURED_TYPES};
use looking::{bound_of, bound_within, shape_number};
use mir::Declaration;

/// Lists the declarations that layouts have been computed from.
#[derive(Drop)]
pub struct Noted<'a> {
    pub library: Lent<'a>,
    pub ids: Vec<ItemId>,
}

impl<'a> Items<'a> for Noted<'a> {
    ghost { from Rattle.specializer.specs.Internal.Terms.Noting use noted_source };

    ghost source = { noted_source };

    #[total]
    fn get(&mut self, id: ItemId) -> Option<&'a Item> {
        self.ids.push(id);
        self.library.item(id)
    }

    #[total]
    fn limits(&self) -> CompilationConfig {
        self.library.limits()
    }
}

/// What is known of a type without laying it out.
#[derive(Clone, Copy)]
pub struct Bound {
    /// It takes about this many words at most. `NONE` means that it may have no layout.
    pub words: u32,
    /// How deeply its fields nest. `NONE` means that the search went too deep, which isn't
    /// remembered.
    pub height: u32,
    /// How many types it holds by value, with repeats.
    held: u32,
    /// Unless this is `NONE`, the type has a layout of at most this many times 16 bytes.
    room: u32,
}

impl Bound {
    #[total]
    pub fn has_layout(self) -> bool
        ensures { IsTrue result → self.height < MAX_EVALUATION_DEPTH }
    {
        self.words != NONE && self.height < MAX_EVALUATION_DEPTH
    }
}

/// `Layouts` doesn't give up on a type whose fields hold at most this many.
#[inline]
#[never_panics]
fn most_held(terms: &Terms<'_>) -> u32 {
    MAX_MEASURED_TYPES.min(terms.noted.limits().max_held_types() / 2)
}

const UNKNOWN: Bound = Bound {
    words: NONE,
    height: NONE,
    held: 0,
    room: NONE,
};

#[derive(Clone, Copy)]
pub struct Shape {
    owner: TermId,
    bound: Bound,
    /// Those of its declaration.
    variants: Span,
    /// The open types of all its variants' fields, and their values.
    declared: Span,
    fields: Span,
    /// It is only laid out when that is needed.
    handle: Option<Concrete>,
}

#[derive(Drop)]
pub struct Shapes {
    /// Each type's place in `all`.
    numbers: Table<Option<u32>>,
    all: Table<Shape>,
}

impl Shapes {
    #[never_panics]
    pub(crate) fn new() -> Self
        ensures { (result.numbers ≡ []) × (result.all ≡ []) }
    {
        Shapes {
            numbers: Table::new(),
            all: Table::new(),
        }
    }

    /// The table only grows as types are looked into.
    #[inline(always)]
    #[never_panics]
    fn number(&self, ty: TermId) -> Option<u32>
        ensures {
            MatchOption result
              (HasNoShape self.now ty)
              λ number. get_elem__ self.now.numbers ty ≡ some (Some number)
        }
    {
        match self.numbers.find(ty) {
            Some(found) => found,
            None => None,
        }
    }
}

impl<'a> Terms<'a> {
    /// Ask it only about a `ShapeId` itself. A field's type comes from [`field`].
    #[total]
    pub fn layouts(&self) -> &Layouts<'a>
        ensures { result.now ≡ self.now.layouts }
    {
        &self.layouts
    }

    /// Of all its variants, if it names a struct or an enum.
    #[never_panics]
    pub(crate) fn field_count(&self, term: TermId) -> usize
        requires { term < length self.now.nodes }
    {
        let node = self.known(term);
        let Kind::Named = node.kind else {
            return 0;
        };
        let Some(declared) = self.noted.library.item(self.items.item(node.payload)) else {
            return 0;
        };
        let Declaration::Type(it) = declared.declaration() else {
            return 0;
        };
        let mut count = 0usize;
        for fields in it.variants {
            count = count.saturating_add(fields.len());
        }
        count
    }
}

/// Whether it is a value, and has a layout if it is a type.
#[inline]
#[never_panics]
pub(crate) fn is_usable(terms: &mut Terms<'_>, term: TermId) -> bool
    requires term { IsTermIfFound terms.old term }
    requires table { HasTable terms.old }
    ensures steps {
        Steps terms.old terms.new λ declarations. IsTrue result → CanUse declarations terms.new term
    }
    ensures found { IsTrue result → ¬ (term ≡ no_index) }
    ensures own { terms.new.own ≡ terms.old.own }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures more { length terms.old.nodes ≤ length terms.new.nodes }
    ensures is_term { IsTrue result → term < length terms.old.nodes }
    ensures function { IsClosedFunction (graph_of terms.old) term → IsTrue result }
{
    if term == NONE {
        return false;
    }
    let node = terms.known(term);
    if node.is_open {
        return false;
    }
    match node.kind {
        Kind::Scalar | Kind::Const | Kind::Impl | Kind::Function => true,
        Kind::MaybeUninit | Kind::Array | Kind::Simd | Kind::Named => can_be_held(terms, term),
        _ => false,
    }
}

#[never_panics]
fn can_be_held(terms: &mut Terms<'_>, ty: TermId) -> bool
    requires term { ty < length terms.old.nodes }
    requires table { HasTable terms.old }
    ensures steps {
        Steps terms.old terms.new λ declarations.
          HasValue terms.old ty
          → IsTrue result
          → (own : Types.Concrete) × (value_of terms.new ty ≡ some own)
            × (is_some (layout_of declarations own) ≡ true)
            × IsBounded (graph_of terms.new) terms.new.shapes ty
    }
    ensures own { terms.new.own ≡ terms.old.own }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures more { length terms.old.nodes ≤ length terms.new.nodes }
{
    let found = bound_if_laid_out(terms, ty);
    if !found.has_layout() {
        return false;
    }
    let most = terms.max_type_depth();
    if (found.room != NONE) & (found.height <= most) {
        return true;
    }
    laid_out(terms, ty).is_some()
}

/// A search that gives up may have met too many repeats. It can't meet too many different types in
/// one that `Layouts` takes, so then it may go on.
#[inline]
#[never_panics]
fn bound_if_laid_out(terms: &mut Terms<'_>, ty: TermId) -> Bound
    requires term { ty < length terms.old.nodes }
    requires table { HasTable terms.old }
    ensures steps {
        Steps terms.old terms.new λ declarations.
          IsBoundedIf terms.new ty result.height
          × FitsIf declarations (graph_of terms.old) ty result
    }
    ensures own { terms.new.own ≡ terms.old.own }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures more { length terms.old.nodes ≤ length terms.new.nodes }
{
    let found = bound_of(terms, ty);
    if found.height != NONE {
        return found;
    }
    if laid_out(terms, ty).is_none() {
        return UNKNOWN;
    }
    bound_within(terms, ty, NONE)
}

#[inline]
#[never_panics]
pub(crate) fn is_type(terms: &Terms<'_>, term: TermId) -> bool
    requires { IsTermIfFound terms.now term }
    ensures { IsTrue result → HasKind (graph_of terms.now) term λ kind. is_type kind ≡ true }
{
    if term == NONE {
        return false;
    }
    terms.known(term).kind.is_type()
}

#[inline]
#[never_panics]
pub(crate) fn bound(terms: &mut Terms<'_>, ty: TermId) -> Bound
    requires term { IsTermIfFound terms.old ty }
    requires table { HasTable terms.old }
    ensures steps {
        Steps terms.old terms.new λ declarations.
          IsBoundedIf terms.new ty result.height
          × FitsIf declarations (graph_of terms.old) ty result
    }
    ensures leaves { Leaves terms.old terms.new }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures more { HasMore terms.old terms.new }
{
    if ty == NONE {
        return UNKNOWN;
    }
    bound_of(terms, ty)
}

/// The type may be open. It gives 0 unless that names a struct or an enum.
#[never_panics]
pub(crate) fn variant_count(terms: &mut Terms<'_>, ty: TermId) -> u32
    requires { ty < length terms.old.nodes }
    ensures steps {
        Steps terms.old terms.new
          λ declarations. HasVariants declarations (graph_of terms.new) ty result
    }
    ensures leaves { Leaves terms.old terms.new }
    ensures pending { terms.new.pending ≡ terms.old.pending }
{
    if terms.known(ty).kind != Kind::Named {
        return 0;
    }
    match recipes::recipe(terms, ty) {
        Some(recipe) if recipe.is_type => recipe.first.len,
        _ => 0,
    }
}

/// Gives `NONE` if there is no such field.
#[inline]
#[never_panics]
pub(crate) fn field(terms: &mut Terms<'_>, ty: TermId, variant: u32, index: u32) -> TermId
    requires term { IsTermIfFound terms.old ty }
    requires table { HasTable terms.old }
    ensures steps {
        Steps terms.old terms.new
          λ declarations. IsField declarations terms.old terms.new ty variant index result
    }
    ensures leaves { Leaves terms.old terms.new }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures is_term { IsTermIfFound terms.new result }
{
    if ty == NONE {
        return NONE;
    }
    let number = shape_number(terms, ty);
    let shape = terms.shapes.all.item(number);
    if variant >= shape.variants.len {
        return element(terms, ty);
    }
    let own = terms.variants.item(shape.variants.at(variant));
    if index >= own.len {
        return NONE;
    }
    field_at(terms, shape, own, index)
}

/// `own` is one of the shape's variants.
#[inline(always)]
#[never_panics]
fn field_at(terms: &Terms<'_>, shape: Shape, own: Span, index: u32) -> TermId
    requires lists { ListsFields terms.now shape }
    requires own { IsIn own (within terms.now.variants shape.variants) × (index < own.len) }
    ensures found {
        get_elem__
          (within terms.now.arguments shape.fields)
          (own.start + index - shape.declared.start)
        ≡ some result
    }
    ensures is_term { result < length terms.now.nodes }
{
    let offset = own.start + index - shape.declared.start;
    terms.arguments.item(shape.fields.at(offset))
}

#[never_panics]
pub(crate) fn element(terms: &Terms<'_>, ty: TermId) -> TermId
    requires { IsTermIfFound terms.now ty }
    ensures is {
        (declarations : Declarations)
        → IsTable declarations terms.now
        → IsElement declarations terms.now ty result
    }
    ensures is_term { IsTermIfFound terms.now result }
{
    if ty == NONE {
        return NONE;
    }
    let node = terms.known(ty);
    if node.arguments.len == 0 {
        return NONE;
    }
    match node.kind {
        Kind::Array | Kind::Simd => terms.known_argument(ty, 0),
        _ => NONE,
    }
}

/// The size and the alignment.
#[never_panics]
pub(crate) fn layout(terms: &mut Terms<'_>, ty: TermId) -> Option<(u64, u64)>
    requires term { IsTermIfFound terms.old ty }
    requires table { HasTable terms.old }
    ensures steps {
        Steps terms.old terms.new
          λ declarations. IfSome result λ it. IsSized declarations (graph_of terms.new) ty it.0 it.1
    }
    ensures own { terms.new.own ≡ terms.old.own }
    ensures pending { terms.new.pending ≡ terms.old.pending }
{
    if ty == NONE {
        return None;
    }
    let shape = laid_out(terms, ty)?;
    let layout = terms.layouts.layout(shape);
    Some((layout.size(), layout.align()))
}

#[inline(always)]
#[never_panics]
pub(crate) fn laid_out(terms: &mut Terms<'_>, ty: TermId) -> Option<ShapeId>
    requires term { ty < length terms.old.nodes }
    requires table { HasTable terms.old }
    ensures steps {
        Steps terms.old terms.new λ declarations. IfSome result λ id.
          (own : Types.Concrete) × (value_of terms.new ty ≡ some own)
          × StandsFor terms.new.layouts declarations id own
    }
    ensures own { terms.new.own ≡ terms.old.own }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures more { length terms.old.nodes ≤ length terms.new.nodes }
{
    let number = shape_number(terms, ty);
    let found = laid::find(&terms.laid.shapes, number, ty);
    if found.is_none() {
        return look_up(terms, ty, number);
    }
    terms.layouts.note_found();
    found
}

#[inline(never)]
#[never_panics]
fn look_up(terms: &mut Terms<'_>, ty: TermId, number: u32) -> Option<ShapeId>
    requires term { ty < length terms.old.nodes }
    requires table { HasTable terms.old }
    requires number { number < length terms.old.shapes.all }
    ensures steps {
        StepsWhen (IsShapeOf terms.old.shapes ty number) terms.old terms.new λ declarations.
          IfSome result λ id.
            (own : Types.Concrete) × (value_of terms.new ty ≡ some own)
            × StandsFor terms.new.layouts declarations id own
    }
    ensures own { terms.new.own ≡ terms.old.own }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures more { length terms.old.nodes ≤ length terms.new.nodes }
{
    let _fits = terms.shapes.all.len();
    let handle = handle_of(terms, ty, number)?;
    let id = terms.layouts.lasting_shape_of(handle)?;
    terms.layouts.note_found();
    laid::keep(&mut terms.laid.shapes, number, Laid { ty, id });
    Some(id)
}

#[inline(always)]
#[never_panics]
pub(crate) fn offset(terms: &mut Terms<'_>, ty: TermId, variant: u32, index: u32) -> Option<u64>
    requires term { ty < length terms.old.nodes }
    requires table { HasTable terms.old }
    ensures steps {
        Steps terms.old terms.new λ declarations. IfSome result λ offset.
          (own : Types.Concrete) × (value_of terms.new ty ≡ some own)
          × HasOffset declarations own variant index offset
    }
{
    let slot = laid::slot(ty, variant, index);
    let found = laid::find_offset(&terms.laid.fields, slot, ty, variant, index);
    if found.is_none() {
        return place(terms, ty, variant, index, slot);
    }
    found
}

#[inline(never)]
#[never_panics]
fn place(terms: &mut Terms<'_>, ty: TermId, variant: u32, index: u32, slot: u32) -> Option<u64>
    requires term { ty < length terms.old.nodes }
    requires table { HasTable terms.old }
    requires slot { slot < 4096 }
    ensures steps {
        Steps terms.old terms.new λ declarations. IfSome result λ offset.
          (own : Types.Concrete) × (value_of terms.new ty ≡ some own)
          × HasOffset declarations own variant index offset
    }
{
    let id = laid_out(terms, ty)?;
    let shape = terms.layouts.find_shape(id)?;
    let offset = shape.offset(variant, index as u64)?;
    let it = Placed {
        ty,
        variant,
        index,
        offset,
    };
    laid::keep(&mut terms.laid.fields, slot, it);
    Some(offset)
}

#[never_panics]
fn handle_of(terms: &mut Terms<'_>, ty: TermId, number: u32) -> Option<Concrete>
    requires term { ty < length terms.old.nodes }
    requires table { HasTable terms.old }
    requires number { number < length terms.old.shapes.all }
    ensures steps {
        StepsWhen (IsShapeOf terms.old.shapes ty number) terms.old terms.new λ declarations.
          IfSome result λ handle.
            (own : Types.Concrete) × (value_of terms.new ty ≡ some own)
            × Denotes terms.new.layouts declarations handle own
    }
    ensures own { terms.new.own ≡ terms.old.own }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures more { length terms.old.nodes ≤ length terms.new.nodes }
{
    match terms.shapes.all.item(number).handle {
        Some(handle) => Some(handle),
        None => lay_out(terms, ty, number),
    }
}

#[never_panics]
fn lay_out(terms: &mut Terms<'_>, ty: TermId, number: u32) -> Option<Concrete>
    requires term { ty < length terms.old.nodes }
    requires table { HasTable terms.old }
    requires number { number < length terms.old.shapes.all }
    ensures steps {
        StepsWhen (IsShapeOf terms.old.shapes ty number) terms.old terms.new λ declarations.
          IfSome result λ handle.
            (own : Types.Concrete) × (value_of terms.new ty ≡ some own)
            × Denotes terms.new.layouts declarations handle own
    }
    ensures own { terms.new.own ≡ terms.old.own }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures more { length terms.old.nodes ≤ length terms.new.nodes }
{
    if !evaluate::has_value(terms, ty) {
        return None;
    }
    let handle = Some(handle_for(terms, ty)?);
    let shape = terms.shapes.all.item(number);
    terms.shapes.all.put(number, Shape { handle, ..shape });
    handle
}
