// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a returned `impl Trait` promises, and the impls that keep those promises.

mod gathering;
pub(crate) mod promised;

ghost { from Rattle.resolve.specs.Scopes use Continues, Declares, IsReady, Stays, items_of };
ghost {
  from Rattle.resolve.specs.Terms use
    AreBounds, ArePromises, HasTrait, HaveTheirTraits, IsBound, IsFact
};
ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits };
ghost { from Rattle.types.specs.Ranges use Grows, HasAll };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };

use crate::definitions::supertraits::{Parts, Visit, is_any_static};
use crate::error::{Outcome, at};
use crate::scope::{Fact, Scope, Subject, impl_types_in, with_bindings_sorted};
use crate::steps::derive::impl_item;
use crate::terms::{Arguments, TraitBound, add_item, extend_from};
use crate::{Error, Feature};
use syntax::{Bound, Ident, List, Type};
use types::proved::Inference;
use types::{
    FullName, Head, Item, LangItem, Lifetime, Origin, Ty, returned_impl_name, returned_type_name,
};
use walk::Preorder;

/// The header of an impl, which has this many more lifetimes than the function.
#[derive(Clone, Copy)]
pub(crate) struct Promise {
    trait_id: base::ItemId,
    bound: Ty,
    lifetime_count: u32,
}

impl Promise {
    fn new(bound: TraitBound, lifetime_count: u32) -> Self
        ensures { (result.trait_id ≡ bound.trait_id) × (result.bound ≡ bound.ty) }
    {
        Promise {
            trait_id: bound.trait_id,
            bound: bound.ty,
            lifetime_count,
        }
    }

    fn shown(&self) -> TraitBound
        ensures { (result.trait_id ≡ self.now.trait_id) × (result.ty ≡ self.now.bound) }
    {
        TraitBound {
            trait_id: self.trait_id,
            ty: self.bound,
        }
    }
}

const CANNOT_PROMISE: Error = Error::Unsupported(Feature::ReturnedTrait);

impl<'a> Scope<'a> {
    /// Lets the types around a hidden one use its impls, which are among `items`, at these arguments.
    pub(crate) fn assume_impls(&mut self, types: &mut Inference, items: &[Item], own: &Arguments)
        requires ready { IsReady self.old types.old }
        requires list { HaveTheirTraits (items_of self.old) items.now }
        requires own { HasAll types.old.table own.now.terms }
        ensures { Declares self.old self.new types.old types.new }
    {
        for index in 0..items.len() {
            self.assume_impl(types, &items[index], own);
        }
    }

    fn assume_impl(&mut self, types: &mut Inference, item: &Item, own: &Arguments)
        requires ready { IsReady self.old types.old }
        requires names { HasItsTraits (items_of self.old) item.now }
        requires own { HasAll types.old.table own.now.terms }
        ensures { Declares self.old self.new types.old types.new }
    {
        let Some(header) = self.items().header_bound(item) else {
            return self.returned.push(Head::Named(item.id()));
        };

        // Its last lifetimes are those of a `for`.
        let mut arguments = own.after(0, 0);
        arguments.levels = base::SmallVec::from_slice(own.levels.as_slice());
        arguments.lifetimes = padded(own.lifetimes.as_slice(), item.generics().lifetimes().len());

        let bound = arguments.apply_bound(types, item.own_table(), header);
        let witness = arguments.make(types, Head::Impl(item.id()));
        self.push_fact(types, Fact::new(bound, witness));
    }

    /// Whether a bound's subject is one of the types that the result hides.
    pub(super) fn is_on_returned(&self, types: &Inference, bound: Ty) -> bool
        requires { Has types.now.table bound }
    {
        matches!(types.children(bound).first(), Some(&ty) if self.returned.contains(&types.head(ty)))
    }

    /// Whether a hidden type is among the arguments of an associated type.
    pub(crate) fn projects_returned(&self, types: &Inference, ty: Ty) -> bool
        requires { Has types.now.table ty }
    {
        let mut walk = Preorder::new((ty, false));
        while let Some((part, is_projected)) = walk.next() {
            let head = types.head(part);
            if is_projected && self.returned.contains(&head) {
                return true;
            }
            let is_inside = is_projected || matches!(head, Head::Part(_));
            walk.enter_with(types.children(part), is_inside);
        }
        false
    }

    /// One more type that a function hides, at the function's own parameters.
    pub(crate) fn hide_another(
        &self,
        types: &mut Inference,
        function: base::ItemId,
        hidden: &mut Vec<Head>,
    ) -> Result<Ty, Error>
        requires ready { IsReady self.now types.old }
        ensures keeps { Grows types.old.table types.new.table }
        ensures has { IfOk result (Has types.new.table) }
    {
        if hidden.len() >= limits::MAX_RETURNED_TYPES {
            return Err(Error::Unsupported(Feature::ManyReturnedTypes));
        }
        let head = Head::Named(function.child(&returned_type_name(hidden.len())));
        hidden.push(head);
        Ok(self.own_arguments(types).make(types, head))
    }

    /// In the function's body, asks that each real type has the traits that are written for it.
    pub(crate) fn require_promised(
        &mut self,
        types: &mut Inference,
        written: Type<'a>,
        reals: &[Ty],
    ) -> Outcome<()>
        requires ready { IsReady self.old types.old }
        requires has { HasAll types.old.table reals.now }
        ensures { Continues self.old self.new types.old types.new }
    {
        let found = impl_types_in(written);
        if reals.len() < found.len() {
            return Err((written.span(), Error::Unavailable));
        }
        for position in 0..found.len() {
            self.add_returned(types, found[position].0, reals[position]);
        }

        for index in 0..found.len() {
            let (span, bounds) = found[index];
            for &bound in &self.trait_bounds(types, reals[index], bounds)? {
                at(span, self.require(types, bound))?;
            }
        }
        Ok(())
    }

    /// The same promises, with another hidden type for each associated type that they leave open.
    pub(crate) fn close_all(
        &self,
        types: &mut Inference,
        function: base::ItemId,
        promises: &[Promise],
        hidden: &mut Vec<Head>,
    ) -> Result<Vec<Promise>, Error>
        requires ready { IsReady self.now types.old }
        requires promises { ArePromises (items_of self.now) types.old.table promises.now }
        ensures keeps { Grows types.old.table types.new.table }
        ensures has { IfOk result (λ it. ArePromises (items_of self.now) types.new.table it) }
    {
        let mut all = Vec::new();
        for &promise in promises {
            let bound = self.closed_bound(types, function, promise, hidden)?;
            all.push(Promise { bound, ..promise });
        }
        Ok(all)
    }

    fn closed_bound(
        &self,
        types: &mut Inference,
        function: base::ItemId,
        promise: Promise,
        hidden: &mut Vec<Head>,
    ) -> Result<Ty, Error>
        requires ready { IsReady self.now types.old }
        requires promise {
            Has types.old.table promise.bound × HasTrait (items_of self.now) promise.trait_id
        }
        ensures keeps { Grows types.old.table types.new.table }
        ensures has { IfOk result (Has types.new.table) }
    {
        let mut bound = promise.bound;
        for index in 1..self.part_count(promise.trait_id)? {
            if !self.is_type_part(promise.trait_id, index) || fixes(types, bound, index) {
                continue;
            }
            // The type would have to take the lifetimes of the `for`.
            if promise.lifetime_count > 0 {
                return Err(Error::Unsupported(Feature::OpenReturnedImpl));
            }

            let value = self.hide_another(types, function, hidden)?;
            let (head, mut more) = Arguments::with_head(types, bound);
            more.push(types.make(Head::Binding(index), &[], &[value]));
            more.terms = with_bindings_sorted(types, more.terms.as_slice());
            bound = more.make(types, head);
        }
        Ok(bound)
    }

    /// Adds what the promised traits say of their associated types.
    pub(crate) fn add_bounds_on_parts(
        &self,
        types: &mut Inference,
        promises: &[Promise],
        found: &mut Vec<TraitBound>,
    ) -> Result<(), Error>
        requires ready { IsReady self.now types.old }
        requires promises { ArePromises (items_of self.now) types.old.table promises.now }
        requires found { AreBounds (items_of self.now) types.old.table found.old }
        ensures keeps { Grows types.old.table types.new.table }
        ensures found { AreBounds (items_of self.now) types.new.table found.new }
    {
        for &promise in promises {
            let whole = self.with_inherited(types, promise.shown(), promises);
            let fact = Fact::new(promise.shown().like(whole), types.leaf(Head::Error));
            self.for_member().add_parts_of(types, fact, found)?;
        }
        Ok(())
    }

    fn add_parts_of(
        &mut self,
        types: &mut Inference,
        fact: Fact,
        found: &mut Vec<TraitBound>,
    ) -> Result<(), Error>
        requires ready { IsReady self.old types.old }
        requires fact { IsFact (items_of self.old) types.old.table fact }
        requires found { AreBounds (items_of self.old) types.old.table found.old }
        ensures keeps { Grows types.old.table types.new.table }
        ensures found { AreBounds (items_of self.old) types.new.table found.new }
    {
        self.add_fact(types, fact);
        for index in 1..self.part_count(fact.trait_id)? {
            if let Some(part) = self.part_fact(types, fact, index) {
                found.push(part.shown().like(self.normalize(types, part.bound)));
            }
        }
        Ok(())
    }

    /// The first of `items` is the type. They gain its impls.
    pub(crate) fn keep_all(
        &self,
        types: &mut Inference,
        path: &FullName,
        origin: Origin,
        promises: &mut Vec<Promise>,
        items: &mut Vec<Item>,
    ) -> Result<(), Error>
        requires ready { IsReady self.now types.old }
        requires promises { ArePromises (items_of self.now) types.old.table promises.old }
        requires list { HaveTheirTraits (items_of self.now) items.old }
        ensures keeps { Grows types.old.table types.new.table }
        ensures promises { ArePromises (items_of self.now) types.new.table promises.new }
        ensures list { HaveTheirTraits (items_of self.now) items.new }
    {
        mark_first(items, self.take_unconditional(promises));

        let all = promises.as_slice();
        for index in 0..all.len() {
            let name = path.child(&returned_impl_name(index));
            add_item(items, self.keep(types, name, all[index], origin)?);
        }
        Ok(())
    }

    pub(crate) fn trait_bounds(
        &mut self,
        types: &mut Inference,
        ty: Ty,
        bounds: List<'a, Bound<'a>>,
    ) -> Outcome<Vec<TraitBound>>
        requires ready { IsReady self.old types.old }
        requires has { Has types.old.table ty }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (λ it. AreBounds (items_of self.old) types.new.table it) }
    {
        let mut all = Vec::new();
        for index in 0..bounds.len() {
            self.push_trait_bound(types, ty, bounds, index, &mut all)?;
        }
        Ok(all)
    }

    fn push_trait_bound(
        &mut self,
        types: &mut Inference,
        ty: Ty,
        bounds: List<'a, Bound<'a>>,
        index: usize,
        all: &mut Vec<TraitBound>,
    ) -> Outcome<()>
        requires ready { IsReady self.old types.old }
        requires has { Has types.old.table ty }
        requires all { AreBounds (items_of self.old) types.old.table all.old }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures all { AreBounds (items_of self.old) types.new.table all.new }
    {
        let Some(bound) = bounds.get(index) else {
            return Ok(());
        };
        if self.is_sized_bound(bound) {
            return Ok(());
        }
        let Bound::Trait {
            is_optional,
            lifetimes,
            path,
        } = bound
        else {
            return Ok(());
        };
        if is_optional {
            return Err((path.span(), Error::OptionalBound));
        }
        all.push(self.trait_bound(types, Subject::Known(ty), path, Some(lifetimes))?);
        Ok(())
    }

    /// `Unconditional` has no impls. It may be implicit for whatever can be called.
    fn take_unconditional(&self, all: &mut Vec<Promise>) -> Option<base::ItemId>
        ensures {
            (table : _)
            → ArePromises (items_of self.now) table all.old
            → ArePromises (items_of self.now) table all.new
        }
    {
        let marker = self.items().lang(LangItem::Unconditional)?;
        let has = |lang: LangItem| position_of(all.as_slice(), self.items().lang(lang)).is_some();
        let is_promised = has(LangItem::Unconditional)
            || self.settings().implicit_unconditional
                && (has(LangItem::Fn) || has(LangItem::FnMut) || has(LangItem::FnOnce));

        if let Some(position) = position_of(all.as_slice(), Some(marker)) {
            all.remove(position);
        }
        if is_promised { Some(marker) } else { None }
    }

    /// A bound that also fixes its supertraits' associated types.
    fn with_inherited(&self, types: &mut Inference, bound: TraitBound, all: &[Promise]) -> Ty
        requires ready { IsReady self.now types.old }
        requires bound { IsBound (items_of self.now) types.old.table bound }
        requires all { ArePromises (items_of self.now) types.old.table all.now }
        ensures keeps { Grows types.old.table types.new.table }
        ensures has { Has types.new.table result }
    {
        // Each bound comes with the index in `added` where its bindings start.
        let mut added = Vec::new();
        let mut walk = Parts::new((bound, 0), 0..self.part_count(bound.trait_id).unwrap_or(0));
        while let Some(visit) = walk.next() {
            match visit {
                Visit::Part((whole, _), index) => {
                    if let Some(id) = self.definitions.supertrait(whole.trait_id, index)
                        && let Some(position) = position_of(all, Some(id))
                    {
                        let inner = (all[position].shown(), added.len());
                        walk.enter(index, inner, 0..self.part_count(id).unwrap_or(0));
                    }
                }
                Visit::End((inner, first), index) => {
                    let fixed = take_bindings(types, inner.ty, &mut added, first);
                    for &part in &types.children(fixed).to_vec() {
                        if matches!(types.head(part), Head::Binding(_)) {
                            added.push(types.make(Head::Binding(index), &[], &[part]));
                        }
                    }
                }
            }
        }
        take_bindings(types, bound.ty, &mut added, 0)
    }

    /// The impl for a promise. It has no members, since it stands for the real type's.
    fn keep(
        &self,
        types: &mut Inference,
        path: FullName,
        promise: Promise,
        origin: Origin,
    ) -> Result<Item, Error>
        requires ready { IsReady self.now types.old }
        requires promise {
            Has types.old.table promise.bound × HasTrait (items_of self.now) promise.trait_id
        }
        ensures keeps { Grows types.old.table types.new.table }
        ensures names { IfOk result (HasItsTraits (items_of self.now)) }
    {
        let trait_id = promise.trait_id;
        let parts = self.items().present_trait(trait_id).parts();
        if fixes_a_family(types, promise.bound, parts)
            || types.contains(promise.bound, Head::Error)
        {
            return Err(CANNOT_PROMISE);
        }

        // A supertrait's associated types are in that trait's impl.
        let mut header = Arguments::of(types, promise.bound);
        let written = std::mem::replace(&mut header.terms, base::SmallVec::new());
        for &part in written.as_slice() {
            match types.head(part) {
                Head::Binding(index) if !self.is_type_part(trait_id, index) => {}
                _ => header.push(part),
            }
        }

        let mut scope = self.for_member();
        for _ in 0..promise.lifetime_count {
            scope.add_lifetime("_");
        }
        let bound = promise.shown().like(header.make(
            types,
            Head::Bound {
                trait_id,
                binds: 0,
                has_self: true,
            },
        ));
        Ok(impl_item(&scope, types, path, bound, Vec::new(), origin))
    }

    /// A trait that says `Self: 'static` counts as `+ 'static`.
    pub(crate) fn promised_lifetime(
        &mut self,
        bounds: List<'a, Bound<'a>>,
        promises: &[Promise],
    ) -> Outcome<Option<Lifetime>>
        ensures keeps { Stays self.old self.new }
    {
        if has_static_trait(self.items(), promises) {
            return Ok(Some(Lifetime::Static));
        }
        match first_lifetime(bounds) {
            Some(name) => Ok(Some(self.lifetime_or_elided(Some(name), name.span())?)),
            None => Ok(None),
        }
    }

    /// With `use<..>`, the type has `'static` in place of each lifetime that is left out. So do the
    /// `hidden` types inside it.
    pub(crate) fn keep_captured(
        &mut self,
        types: &Inference,
        bounds: List<'a, Bound<'a>>,
        promises: &[Promise],
        hidden: &[Head],
        own: &mut Arguments,
    ) -> Outcome<()>
        requires ready { IsReady self.old types.now }
        requires promises { ArePromises (items_of self.old) types.now.table promises.now }
        requires own { HasAll types.now.table own.old.terms }
        ensures keeps { Stays self.old self.new }
        ensures own { HasAll types.now.table own.new.terms }
    {
        let Some(names) = captures_in(bounds)? else {
            return Ok(());
        };
        let captured = self.captured_lifetimes(names)?;

        let all = std::mem::replace(&mut own.lifetimes, base::SmallVec::new());
        for &lifetime in all.as_slice() {
            let stays = captured.contains(&lifetime)
                || self.is_in_a_bound(types, promises, hidden, lifetime);
            own.lifetimes
                .push(if stays { lifetime } else { Lifetime::Static });
        }
        Ok(())
    }

    /// The type has every type and const parameter, named or not.
    fn captured_lifetimes(&mut self, names: List<'a, syntax::Ident<'a>>) -> Outcome<Vec<Lifetime>>
        ensures { Stays self.old self.new }
    {
        let mut captured = Vec::new();
        for index in 0..names.len() {
            let name = names.element(index);
            if name.as_str().starts_with("'") {
                captured.push(self.lifetime_or_elided(Some(name), name.span())?);
            } else if name.as_str() != "Self" && self.parameter_named(name.as_str()).is_none() {
                return Err((name.span(), Error::UnknownName));
            }
        }
        Ok(captured)
    }

    fn is_in_a_bound(
        &self,
        types: &Inference,
        promises: &[Promise],
        ignored: &[Head],
        lifetime: Lifetime,
    ) -> bool
        requires ready { IsReady self.now types.now }
        requires promises { ArePromises (items_of self.now) types.now.table promises.now }
    {
        for promise in promises {
            if mentions(types, promise.bound, lifetime, 1, ignored) {
                return true;
            }
        }
        for fact in self.facts() {
            if !self.is_on_returned(types, fact.bound)
                && mentions(types, fact.bound, lifetime, 0, &[])
            {
                return true;
            }
        }
        false
    }
}

fn padded(lifetimes: &[Lifetime], count: usize) -> base::SmallVec<Lifetime> {
    let mut all = base::SmallVec::from_slice(lifetimes);
    for _ in lifetimes.len()..count {
        all.push(Lifetime::Inferred);
    }
    all
}

fn captures_in<'a>(bounds: List<'a, Bound<'a>>) -> Outcome<Option<List<'a, syntax::Ident<'a>>>> {
    let mut found = None;
    for index in 0..bounds.len() {
        if let Bound::Use { span, names } = bounds.element(index) {
            if found.is_some() {
                return Err((span, Error::MisplacedBound));
            }
            found = Some(names);
        }
    }
    Ok(found)
}

fn has_static_trait(items: &types::Items, promises: &[Promise]) -> bool {
    for promise in promises {
        if is_any_static(items, &[promise.shown()]) {
            return true;
        }
    }
    false
}

fn first_lifetime<'a>(bounds: List<'a, Bound<'a>>) -> Option<Ident<'a>> {
    for index in 0..bounds.len() {
        if let Bound::Lifetime(name) = bounds.element(index) {
            return Some(name);
        }
    }
    None
}

fn mark_first(items: &mut Vec<Item>, marker: Option<base::ItemId>)
    ensures {
        (known : _) → HaveTheirTraits known items.old → HaveTheirTraits known items.new
    }
{
    if let Some(id) = marker
        && !items.is_empty()
    {
        let marked = with_marker(&items[0], id);
        items[0] = marked;
    }
}

fn with_marker(item: &Item, id: base::ItemId) -> Item
    ensures { (items : _) → HasItsTraits items item.now → HasItsTraits items result }
{
    let mut draft = item.draft();
    draft.add_marker(id, Vec::new());
    item.edited(draft)
}

fn fixes_a_family(types: &Inference, bound: Ty, parts: &[types::Part]) -> bool
    requires { Has types.now.table bound }
{
    for &part in types.children(bound) {
        if let Head::Binding(index) = types.head(part)
            && let Some(types::Part::Family(_)) = parts.get(index as usize)
        {
            return true;
        }
    }
    false
}

fn fixes(types: &Inference, bound: Ty, index: u32) -> bool
    requires { Has types.now.table bound }
{
    for &part in types.children(bound) {
        if types.head(part) == Head::Binding(index) {
            return true;
        }
    }
    false
}

/// Moves the bindings from index `first` on into the bound.
fn take_bindings(types: &mut Inference, bound: Ty, bindings: &mut Vec<Ty>, first: usize) -> Ty
    requires bound { Has types.old.table bound }
    requires bindings { HasAll types.old.table bindings.old }
    ensures keeps { Grows types.old.table types.new.table }
    ensures has { Has types.new.table result }
    ensures bindings { HasAll types.new.table bindings.new }
{
    let (head, mut whole) = (types.head(bound), Arguments::of(types, bound));
    extend_from(&mut whole.terms, bindings.as_slice(), first);
    bindings.truncate(first);
    whole.make(types, head)
}

fn position_of(all: &[Promise], wanted: Option<base::ItemId>) -> Option<usize>
    ensures { IfSome result (λ it. it < length all.now) }
{
    for index in 0..all.len() {
        if Some(all[index].trait_id) == wanted {
            return Some(index);
        }
    }
    None
}

/// It passes over the type's first `skipped` parts, and the lifetimes of each `ignored` head.
fn mentions(types: &Inference, ty: Ty, lifetime: Lifetime, skipped: usize, ignored: &[Head]) -> bool
    requires { Has types.now.table ty }
{
    let parts = types.children(ty);
    let mut walk = Preorder::over(&parts[skipped.min(parts.len())..]);
    while let Some(part) = walk.next() {
        if types.lifetimes(part).contains(&lifetime) && !ignored.contains(&types.head(part)) {
            return true;
        }
        walk.enter(types.children(part));
    }
    types.lifetimes(ty).contains(&lifetime)
}
