// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Substituting into types and comparing them. Unlike inference, this keeps their lifetimes and levels.

mod binders;
mod comparing;
mod rebinding;

ghost { from Rattle.resolve.specs.Terms use Adds, HasTrait, HaveTheirTraits };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits, KeepsTraits, NamesATrait };
ghost {
  from Rattle.types.specs.Known use
    AddsFrom, AddsHead, AddsNode, AddsNothing, IsCopiedWith, MentionsWith, NamesTrait
};
ghost { from Rattle.types.specs.Ranges use Grows, HasAll, HasBoth };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };
ghost { from native.List use get_elem? as slice_get };

use base::{ItemId, SmallVec};
use binders::shift;
pub(crate) use binders::{
    add_bound_lifetimes, add_needed_lifetimes, names_outer_binder, out_of_binder, shift_lifetime,
    under_binder, unshift, unshift_lifetime,
};
pub(crate) use comparing::{are_all_same, are_same, may_be_at_levels_of};
pub(crate) use rebinding::Rebinding;
use types::proved::Inference;
use types::{Head, Interner, Level, Lifetime, Table, Ty, levels_at};
use walk::{Postorder, Preorder, Step};

/// An argument for each of an item's parameters.
#[derive(Drop)]
pub(crate) struct Arguments {
    pub(crate) lifetimes: SmallVec<Lifetime>,
    /// A level that has none is the bare level.
    pub(crate) levels: SmallVec<Option<Level>>,
    pub(crate) terms: SmallVec<Ty>,
}

/// A bound, with the trait that its head names.
#[derive(Clone, Copy)]
pub(crate) struct TraitBound {
    pub(crate) trait_id: ItemId,
    pub(crate) ty: Ty,
}

impl TraitBound {
    /// As a `dyn` lists it, with no arguments.
    pub(crate) fn listed(items: &types::Items, types: &mut Inference, trait_id: ItemId) -> Self
        ensures keeps { Adds items.now types.old types.new }
        ensures has { Has types.new.table result.ty }
        ensures is { result.trait_id ≡ trait_id }
    {
        let head = Head::Bound {
            trait_id,
            binds: 0,
            has_self: false,
        };
        TraitBound {
            trait_id,
            ty: types.make(items.counted(types, head, 0), &[], &[]),
        }
    }

    /// With no lifetimes and no binder. `Self` is the first argument.
    pub(crate) fn new(
        items: &types::Items,
        types: &mut Inference,
        trait_id: ItemId,
        arguments: &[Ty],
    ) -> Self
        requires { HasAll types.old.table arguments.now }
        ensures keeps { Adds items.now types.old types.new }
        ensures has { Has types.new.table result.ty }
        ensures is { result.trait_id ≡ trait_id }
    {
        TraitBound {
            trait_id,
            ty: types.bound(items, trait_id, arguments),
        }
    }

    /// On a type that is under the bound's `for<..>`, which binds this many lifetimes.
    pub(crate) fn for_all(
        items: &types::Items,
        types: &mut Inference,
        trait_id: ItemId,
        binds: u32,
        subject: Ty,
    ) -> Self
        requires { Has types.old.table subject }
        ensures keeps { Adds items.now types.old types.new }
        ensures has { Has types.new.table result.ty }
        ensures is { result.trait_id ≡ trait_id }
    {
        let head = Head::Bound {
            trait_id,
            binds,
            has_self: true,
        };
        TraitBound {
            trait_id,
            ty: types.make(items.counted(types, head, 1), &[], &[subject]),
        }
    }

    /// Another bound of the same trait.
    pub(crate) fn like(self, ty: Ty) -> Self
        ensures { (result.trait_id ≡ self.trait_id) × (result.ty ≡ ty) }
    {
        TraitBound { ty, ..self }
    }

    /// With the levels of another bound of the same trait.
    pub(crate) fn at_levels_of(self, types: &mut Inference, other: Ty) -> Self
        requires { HasBoth types.old.table self.ty other }
        ensures keeps { AddsNothing types.old.table types.new.table }
        ensures has { Has types.new.table result.ty }
        ensures is { result.trait_id ≡ self.trait_id }
    {
        if types.levels(other).is_empty() {
            return self;
        }
        let (head, mut arguments) = Arguments::with_head(types, self.ty);
        arguments.levels = SmallVec::from_slice(types.levels(other));
        self.like(arguments.make(types, head))
    }
}

impl Arguments {
    pub(crate) fn new() -> Self
        ensures { length result.terms ≡ 0 }
    {
        Arguments {
            lifetimes: SmallVec::new(),
            levels: SmallVec::new(),
            terms: SmallVec::new(),
        }
    }

    /// Those of a named type or an impl's witness.
    pub(crate) fn of(types: &Inference, ty: Ty) -> Self
        requires { Has types.now.table ty }
        ensures { HasAll types.now.table result.terms }
    {
        Arguments {
            lifetimes: SmallVec::from_slice(types.lifetimes(ty)),
            levels: SmallVec::from_slice(types.levels(ty)),
            terms: SmallVec::from_slice(types.children(ty)),
        }
    }

    /// The same, after the term's head.
    pub(crate) fn with_head(types: &Inference, ty: Ty) -> (Head, Self)
        requires { Has types.now.table ty }
        ensures has { HasAll types.now.table result.1.terms }
        ensures known { MentionsWith types.now.table result.0 (length result.1.terms) }
    {
        let (head, children) = types.node(ty);
        (
            head,
            Arguments {
                lifetimes: SmallVec::from_slice(types.lifetimes(ty)),
                levels: SmallVec::from_slice(types.levels(ty)),
                terms: SmallVec::from_slice(children),
            },
        )
    }

    /// Those of a trait, given a bound and its witness.
    pub(crate) fn of_trait(types: &mut Inference, bound: Ty, witness: Ty) -> Self
        requires { HasBoth types.old.table bound witness }
        ensures keeps { AddsNothing types.old.table types.new.table }
        ensures has { HasAll types.new.table result.terms }
    {
        let outside = arguments_outside(types, bound);
        let mut arguments = Arguments {
            lifetimes: SmallVec::from_slice(types.lifetimes(outside)),
            levels: SmallVec::from_slice(types.levels(outside)),
            terms: SmallVec::from_slice(trait_arguments(types, outside)),
        };
        arguments.terms.push(witness);
        arguments
    }

    /// It is a flaw if these are too few for the head.
    pub(crate) fn make_counted(&self, items: &types::Items, types: &mut Inference, head: Head) -> Ty
        requires { HasAll types.old.table self.now.terms }
        ensures keeps { Adds items.now types.old types.new }
        ensures has { Has types.new.table result }
    {
        let counted = items.counted(types, head, self.terms.len());
        self.make(types, counted)
    }

    /// The reverse: a bound with no `for<..>`, which is still a binder.
    pub(crate) fn make_bound(
        &self,
        items: &types::Items,
        types: &mut Inference,
        trait_id: ItemId,
        has_self: bool,
    ) -> TraitBound
        requires { HasAll types.old.table self.now.terms }
        ensures keeps { Adds items.now types.old types.new }
        ensures has { Has types.new.table result.ty }
        ensures is { result.trait_id ≡ trait_id }
    {
        let outside = self.make(types, Head::Tuple);
        let inside = under_binder(types, outside);
        let head = Head::Bound {
            trait_id,
            binds: 0,
            has_self,
        };
        let ty = Arguments::of(types, inside).make_counted(items, types, head);
        TraitBound { trait_id, ty }
    }

    /// Without the first few of each, and with no level.
    pub(crate) fn after(&self, lifetime_count: usize, term_count: usize) -> Self
        ensures { (table : _) → HasAll table self.now.terms → HasAll table result.terms }
    {
        let mut rest = Arguments::new();
        if let Some(lifetimes) = self.lifetimes.as_slice().get(lifetime_count..) {
            rest.lifetimes.extend_from_slice(lifetimes);
        }
        extend_from(&mut rest.terms, self.terms.as_slice(), term_count);
        rest
    }

    /// Adds a family's own, which follow the outer witness in an `Apply`.
    pub(crate) fn add_own(&mut self, applied: &Arguments)
        ensures {
            (table : _)
            → HasAll table self.old.terms
            → HasAll table applied.now.terms
            → HasAll table self.new.terms
        }
    {
        self.lifetimes
            .extend_from_slice(applied.lifetimes.as_slice());
        extend_from(&mut self.terms, applied.terms.as_slice(), 1);
    }

    #[inline]
    pub(crate) fn push(&mut self, ty: Ty)
        ensures {
            (table : _) → HasAll table self.old.terms → Has table ty → HasAll table self.new.terms
        }
    {
        self.terms.push(ty);
    }

    pub(crate) fn extend(&mut self, more: &[Ty])
        ensures has {
            (table : _)
            → HasAll table self.old.terms
            → HasAll table more.now
            → HasAll table self.new.terms
        }
        ensures count { length self.old.terms ≤ length self.new.terms }
    {
        extend_from(&mut self.terms, more, 0);
    }

    pub(crate) fn make(&self, types: &mut Inference, head: Head) -> Ty
        requires { HasAll types.old.table self.now.terms }
        ensures keeps { AddsNode types.old.table types.new.table head (length self.now.terms) }
        ensures has { Has types.new.table result }
    {
        types.make_with_levels(
            head,
            self.lifetimes.as_slice(),
            self.levels.as_slice(),
            self.terms.as_slice(),
        )
    }

    /// If there is none, this notes a flaw and gives `()`.
    #[inline]
    pub(crate) fn term(&self, types: &mut Inference, index: usize) -> Ty
        requires { HasAll types.old.table self.now.terms }
        ensures keeps { AddsNothing types.old.table types.new.table }
        ensures has { Has types.new.table result }
    {
        let terms = self.terms.as_slice();
        if index < terms.len() {
            return terms[index];
        }
        types.note_flaw();
        types.leaf(Head::Tuple)
    }

    /// For a lifetime that is under no binder.
    pub(crate) fn instance_of(&self, types: &Inference, lifetime: Lifetime) -> Lifetime {
        match lifetime {
            Lifetime::Declared(index) => self.lifetime(types, index as usize),
            other => other,
        }
    }

    #[inline]
    fn lifetime(&self, types: &Inference, index: usize) -> Lifetime {
        let lifetimes = self.lifetimes.as_slice();
        if index < lifetimes.len() {
            return lifetimes[index];
        }
        types.note_flaw();
        Lifetime::Static
    }

    /// Copies a type from the item's table.
    pub(crate) fn apply(&self, types: &mut Inference, from: &Table, ty: Ty) -> Ty
        requires own { HasAll types.old.table self.now.terms }
        requires declared { Has from.now ty }
        ensures keeps { AddsFrom types.old.table types.new.table from.now }
        ensures has { Has types.new.table result }
    {
        self.apply_at(types, from, ty, &[])
    }

    /// The same, where each part of the last term is taken at these lifetimes.
    pub(crate) fn apply_at(
        &self,
        types: &mut Inference,
        from: &Table,
        ty: Ty,
        taken: &[Lifetime],
    ) -> Ty
        requires own { HasAll types.old.table self.now.terms }
        requires declared { Has from.now ty }
        ensures keeps { AddsFrom types.old.table types.new.table from.now }
        ensures has { Has types.new.table result }
    {
        if from.children_at(ty).is_empty() {
            return self.apply_to_head(types, from, ty, taken, 0, &[]);
        }

        // A part comes before its whole, so there are fewer binders than this.
        let _count = from.len();
        let mut walk = Postorder::new((ty, 0u32));
        loop {
            match walk.step() {
                Step::Enter((part, binders)) if !from.children_at(part).is_empty() => {
                    let inner = binders + from.head_at(part).binds_lifetimes() as u32;
                    walk.open_with((part, binders), from.children_at(part), inner);
                }
                Step::Enter((part, binders)) | Step::Leave((part, binders)) => {
                    let copy = self.apply_to_head(
                        types,
                        from,
                        part,
                        taken,
                        binders,
                        walk.results(),
                    );
                    walk.finish(copy);
                }
                Step::Done => return walk.result(),
            }
        }
    }

    /// The bound comes after its trait.
    pub(crate) fn apply_bound(
        &self,
        types: &mut Inference,
        from: &Table,
        bound: (ItemId, Ty),
    ) -> TraitBound
        requires own { HasAll types.old.table self.now.terms }
        requires declared { Has from.now bound.1 }
        ensures keeps { AddsFrom types.old.table types.new.table from.now }
        ensures has { Has types.new.table result.ty × (result.trait_id ≡ bound.0) }
    {
        TraitBound {
            trait_id: bound.0,
            ty: self.apply(types, from, bound.1),
        }
    }

    /// Those of the trait in an item's bound that has no `for<..>`, as they read outside it.
    pub(crate) fn apply_to_trait(&self, types: &mut Inference, from: &Table, bound: Ty) -> Self
        requires own { HasAll types.old.table self.now.terms }
        requires declared { Has from.now bound }
        ensures keeps { AddsFrom types.old.table types.new.table from.now }
        ensures has { HasAll types.new.table result.terms }
    {
        let mut terms = SmallVec::new();
        for &part in from.children_at(bound) {
            if !matches!(from.head_at(part), Head::Binding(_)) {
                terms.push(self.apply(types, from, part));
            }
        }
        Arguments {
            lifetimes: self.instances_of(types, from.lifetimes_at(bound)),
            levels: levels_at(
                from.levels(bound),
                self.levels.as_slice(),
                types.bare_level(),
            ),
            terms,
        }
    }

    fn instances_of(&self, types: &Inference, lifetimes: &[Lifetime]) -> SmallVec<Lifetime> {
        let mut instances = SmallVec::new();
        for &lifetime in lifetimes {
            instances.push(self.instance_of(types, lifetime));
        }
        instances
    }

    /// Copies a type that is under this many binders, given the copies of its parts.
    fn apply_to_head(
        &self,
        types: &mut Inference,
        from: &Table,
        ty: Ty,
        taken: &[Lifetime],
        binders: u32,
        parts: &[Ty],
    ) -> Ty
        requires own { HasAll types.old.table self.now.terms }
        requires declared { Has from.now ty }
        requires parts { HasAll types.old.table parts.now }
        requires binders { binders < 4294967295 }
        requires enough { IsCopiedWith from.now ty (length parts.now) }
        ensures keeps { AddsFrom types.old.table types.new.table from.now }
        ensures has { Has types.new.table result }
    {
        let head = from.head_for(ty, parts);
        if let Head::Parameter(index) = head {
            let argument = self.term(types, index as usize);
            return shift(types, argument, binders);
        }

        let inner = binders + head.binds_lifetimes() as u32;
        let mut lifetimes = SmallVec::new();
        for &lifetime in from.lifetimes_at(ty) {
            lifetimes.push(match lifetime {
                Lifetime::Declared(index) => shift_lifetime(
                    self.lifetime(types, index as usize),
                    inner,
                    0,
                ),
                other => other,
            });
        }
        if !taken.is_empty() && self.is_part_of_last(from, ty) {
            for &named in taken {
                lifetimes.push(named.under(inner));
            }
        }
        let levels = levels_at(from.levels(ty), self.levels.as_slice(), types.bare_level());
        types.make_with_levels(head, lifetimes.as_slice(), levels.as_slice(), parts)
    }

    fn is_part_of_last(&self, from: &Table, ty: Ty) -> bool
        requires { Has from.now ty }
    {
        if let (Head::Part(_), &[witness]) = (from.head_at(ty), from.children_at(ty))
            && let Head::Parameter(index) = from.head_at(witness)
        {
            return index as usize == self.terms.len().saturating_sub(1);
        }
        false
    }
}

pub(crate) fn trait_of(head: Head) -> Option<ItemId>
    ensures { IfSome result (NamesTrait head) }
{
    match head {
        Head::Bound { trait_id, .. } => Some(trait_id),
        _ => None,
    }
}

/// A bound's `Self` and its trait's other arguments.
pub(crate) fn trait_arguments(types: &Inference, bound: Ty) -> &[Ty]
    requires { Has types.now.table bound }
    ensures { HasAll types.now.table result.now }
{
    let parts = types.children(bound);
    let mut count = 0;
    while count < parts.len() && !matches!(types.head(parts[count]), Head::Binding(_)) {
        count += 1;
    }
    &parts[..count]
}

/// Copies a type into an item's table.
pub(crate) fn intern(types: &Inference, ty: Ty, table: &mut Interner) -> Ty
    requires { Has types.now.table ty }
    ensures grows { Grows table.old.table table.new.table }
    ensures has { Has table.new.table result }
    ensures traits { KeepsTraits table.old.table table.new.table }
{
    if types.children(ty).is_empty() {
        return table.add_with_levels(types.head(ty), types.lifetimes(ty), types.levels(ty), &[]);
    }

    let mut walk = Postorder::new(ty);
    loop {
        match walk.step() {
            Step::Enter(part) if !types.children(part).is_empty() => {
                walk.open(part, types.children(part));
            }
            Step::Enter(part) | Step::Leave(part) => {
                let copy = table.add_with_levels(
                    types.head(part),
                    types.lifetimes(part),
                    types.levels(part),
                    walk.results(),
                );
                walk.finish(copy);
            }
            Step::Done => return walk.result(),
        }
    }
}

/// Whether a type that a body wrote has a lifetime that isn't inferred. What `_` stands for doesn't count.
pub fn names_lifetime(types: &Inference, ty: Ty) -> bool
    requires { Has types.now.table ty }
{
    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        if types.resolve(part) != part {
            continue;
        }
        for &lifetime in types.table().lifetimes_at(part) {
            if is_named_lifetime(lifetime) {
                return true;
            }
        }
        walk.enter(types.table().children_at(part));
    }
    false
}

/// The same for a level.
pub(crate) fn names_level(types: &Inference, ty: Ty) -> bool
    requires { Has types.now.table ty }
{
    if !types.table().has_levels() {
        return false;
    }
    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        if types.resolve(part) != part {
            continue;
        }
        if !types.table().levels(part).is_empty() {
            return true;
        }
        walk.enter(types.table().children_at(part));
    }
    false
}

/// Whether it has what inference ignores.
pub fn names_lifetime_or_level(types: &Inference, ty: Ty) -> bool
    requires { Has types.now.table ty }
{
    names_lifetime(types, ty) || names_level(types, ty)
}

pub(crate) fn is_named_lifetime(lifetime: Lifetime) -> bool {
    matches!(lifetime, Lifetime::Static | Lifetime::Declared(_))
}

/// Adds those from this position on.
pub(crate) fn extend_from(list: &mut SmallVec<Ty>, more: &[Ty], first: usize)
    ensures has {
        (table : _) → HasAll table list.old → HasAll table more.now → HasAll table list.new
    }
    ensures count { length list.old ≤ length list.new }
{
    for index in first..more.len() {
        list.push(more[index]);
    }
}

pub(crate) fn after_first(types: &Inference, list: &[Ty]) -> SmallVec<Ty>
    ensures { (table : _) → HasAll table list.now → HasAll table result }
{
    if list.is_empty() {
        types.note_flaw();
    }
    let mut rest = SmallVec::new();
    extend_from(&mut rest, list, 1);
    rest
}

/// For an index that is in range if every type has the right arguments.
#[inline]
pub(crate) fn nth<T: Copy>(list: &[T], index: usize) -> Result<T, crate::Error>
    ensures { IfOk result (λ it. slice_get list.now index ≡ Some it) }
{
    match list.get(index) {
        Some(&it) => Ok(it),
        None => Err(crate::Error::Internal),
    }
}

/// In the order of their keys. Those with the same key stay in order.
pub(crate) fn sorted(mut keyed: Vec<((u8, u64), Ty)>) -> SmallVec<Ty>
    ensures { (table : _) → All (λ it. Has table it.1) keyed → HasAll table result }
{
    keyed.sort_by_key(|it| it.0);
    without_keys(&keyed)
}

fn without_keys(keyed: &[((u8, u64), Ty)]) -> SmallVec<Ty>
    ensures { (table : _) → All (λ it. Has table it.1) keyed.now → HasAll table result }
{
    let mut list = SmallVec::new();
    for &(_, ty) in keyed {
        list.push(ty);
    }
    list
}

pub(crate) fn function_type(
    types: &mut Inference,
    output: Ty,
    inputs: &[Ty],
    head: Head,
    level: Option<Level>,
) -> Ty
    requires inputs { HasAll types.old.table inputs.now }
    requires has { Has types.old.table output }
    ensures keeps { AddsHead types.old.table types.new.table head }
    ensures has { Has types.new.table result }
{
    let mut parts = Arguments::new();
    parts.levels.push(level);
    parts.push(output);
    parts.extend(inputs);
    parts.make(types, head)
}

/// A bound is a binder even if it binds nothing. This has its arguments as they read outside it.
pub(crate) fn arguments_outside(types: &mut Inference, bound: Ty) -> Ty
    requires { Has types.old.table bound }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { Has types.new.table result }
{
    if !matches!(types.head(bound), Head::Bound { binds: 0, .. })
        || has_plain_arguments(types, bound)
        || !types.any_has_bound_lifetime(&[bound])
    {
        return bound;
    }
    let arguments = Arguments {
        lifetimes: SmallVec::from_slice(types.lifetimes(bound)),
        levels: SmallVec::from_slice(types.levels(bound)),
        terms: SmallVec::from_slice(trait_arguments(types, bound)),
    };
    let inside = arguments.make(types, Head::Tuple);
    out_of_binder(types, inside, 0)
}

/// A bound's subject, as its built-in witness holds it.
pub(crate) fn subject_outside(types: &mut Inference, bound: Ty) -> Ty
    requires { Has types.old.table bound }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { Has types.new.table result }
{
    let outside = arguments_outside(types, bound);
    types.child(outside, 0)
}

fn has_plain_arguments(types: &mut Inference, bound: Ty) -> bool
    requires { Has types.old.table bound }
    ensures { types.new ≡ types.old }
{
    types.find_plain(bound);
    for lifetime in types.lifetimes(bound) {
        if matches!(lifetime, Lifetime::HigherRanked { .. }) {
            return false;
        }
    }
    for &argument in types.children(bound) {
        if !types.is_plain(argument) {
            return false;
        }
    }
    true
}

/// The same as [`intern`], for a bound.
pub(crate) fn intern_bound(types: &Inference, bound: TraitBound, table: &mut Interner) -> Ty
    requires { Has types.now.table bound.ty }
    ensures grows { Grows table.old.table table.new.table }
    ensures traits { KeepsTraits table.old.table table.new.table }
    ensures has { Has table.new.table result }
    ensures names {
        (items : _)
        → HasTrait items bound.trait_id
        → NamesATrait items table.new.table (Some result)
    }
{
    let mut parts = SmallVec::new();
    for &part in types.children(bound.ty) {
        parts.push(intern(types, part, table));
    }

    let binds = match types.head(bound.ty) {
        Head::Bound { binds, .. } => binds,
        _ => 0,
    };
    table.add_bound(
        bound.trait_id,
        binds,
        types.lifetimes(bound.ty),
        types.levels(bound.ty),
        parts.as_slice(),
    )
}

pub(crate) fn add_item(all: &mut Vec<types::Item>, item: types::Item)
    ensures {
        (items : _)
        → HaveTheirTraits items all.old
        → HasItsTraits items item
        → HaveTheirTraits items all.new
    }
{
    all.push(item);
}

pub(crate) fn add_items(all: &mut Vec<types::Item>, more: Vec<types::Item>)
    ensures {
        (items : _)
        → HaveTheirTraits items all.old
        → HaveTheirTraits items more
        → HaveTheirTraits items all.new
    }
{
    for item in more {
        add_item(all, item);
    }
}
