// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function that returns `impl Trait`. Its body is checked with the real types, which it returns as they are.

ghost { from Rattle.typeck.specs.Ids use Grows, HasAnyTy, HasHidden, HasImpl, HasTy, Makes };
ghost { from Rattle.types.specs.Table use HasAny };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::checker::Checker;
use crate::context::Hidden;
use crate::{Error, Feature};
use base::{ItemId, SmallVec, Span};
use types::{Goal, Head, Item, Items, Origin, Part, Table, Ty, parts_of, trait_in};
use walk::{Postorder, Step};

/// An impl of a hidden type, and a witness of the real type's that it has to stand for.
type Route = (ItemId, Ty);

impl<'src> Checker<'src> {
    /// Also gives the result with the real types in it.
    #[cold]
    pub(crate) fn hide(&mut self, written: syntax::Type<'src>, output: Ty) -> (Hidden, Ty)
        requires { HasTy self.old.cx output }
        ensures {
            Grows self.old.cx self.new.cx
            × HasHidden self.new.cx result.0
            × HasTy self.new.cx result.1
        }
    {
        let (span, hidden) = (self.at(written.span()), self.fresh_hidden());
        self.cx.set_own_result(span, hidden);

        let reals = self.cx.tuple_fields(hidden.real);
        if let Err((at, error)) = self.cx.require_promised(written, reals.as_slice()) {
            self.report(self.at(at), Error::Unresolved(error));
        }
        self.cx.defer(span);
        (hidden, self.revealed(hidden, output))
    }

    /// An `async fn`'s written result, as its future's impl has it. A body picks a bound without regard to
    /// lifetimes, so its own reading could be another type.
    #[cold]
    pub(crate) fn declared_output(&mut self, written: syntax::Type<'src>, function: &Item) -> Ty
        ensures { Makes self.old.cx self.new.cx result }
    {
        // The header's check doesn't reach this type, so it is resolved here to check its bounds.
        if !self.cx.items().returns_hidden(function) {
            self.resolve_type(written);
        }

        let owner = function.id().child("future").child("impl-Future");
        if self.cx.is_impl(owner) {
            let (item, future) = self.cx.impl_of(owner);
            if let Some(output) = output_in(item.table(), future.implements()) {
                self.cx.note_read(owner);
                return self.own_type(self.at(written.span()), item, output);
            }
        }
        self.cx.note_flaw();
        self.fresh()
    }

    fn fresh_hidden(&mut self) -> Hidden
        ensures { Grows self.old.cx self.new.cx × HasHidden self.new.cx result }
    {
        let (items, function) = (self.cx.items(), self.cx.own_id());
        let real = self.fresh_tuple(items.returned_types(function).len());
        let witnesses = self.fresh_tuple(items.returned_impls(function).len());
        Hidden { real, witnesses }
    }

    fn fresh_tuple(&mut self, count: usize) -> Ty
        ensures { Makes self.old.cx self.new.cx result }
    {
        let mut unknowns = SmallVec::new();
        for _ in 0..count {
            unknowns.push(self.fresh());
        }
        self.cx.tuple(unknowns.as_slice())
    }

    /// Whether it is one of the function's hidden types, or an impl of one.
    fn is_hidden(&self, ty: Ty) -> bool
        requires { HasTy self.now.cx ty }
    {
        let function = self.cx.own_id();
        match self.cx.head(ty) {
            Head::Named(id) => self.cx.items().returner_of(id) == Some(function),
            Head::Impl(id) => {
                self.cx.is_impl(id) && self.cx.impl_of(id).1.origin() == Origin::Opaque(function)
            }
            _ => false,
        }
    }

    /// What such a type or impl stands for.
    fn real_of(&self, hidden: Hidden, head: Head) -> Option<Ty>
        requires { HasHidden self.now.cx hidden }
        ensures { HasAnyTy self.now.cx result }
    {
        let (items, function) = (self.cx.items(), self.cx.own_id());
        let (all, index) = match head {
            Head::Named(id) => (hidden.real, items.returned_index(function, id)?),
            Head::Impl(id) => {
                let impls = items.returned_impls(function);
                (hidden.witnesses, impls.iter().position(|it| *it == id)?)
            }
            _ => return None,
        };
        let fields = self.cx.tuple_fields(all);
        Some(self.cx.type_at(fields.as_slice(), index))
    }

    fn holds_hidden(&self, ty: Ty) -> bool
        requires { HasTy self.now.cx ty }
    {
        self.cx.any_part(&[ty], |part| self.is_hidden(part))
    }

    fn revealed(&mut self, hidden: Hidden, ty: Ty) -> Ty
        requires { HasHidden self.old.cx hidden × HasTy self.old.cx ty }
        ensures { Makes self.old.cx self.new.cx result }
    {
        let mut walk = Postorder::new((ty, self.cx.head(ty)));
        'parts: loop {
            match walk.step() {
                Step::Enter((part, _)) if !self.holds_hidden(part) => walk.finish(part),
                Step::Enter((part, _))
                    if let Some(real) = self.real_of(hidden, self.cx.head(part)) => {
                    walk.finish(real)
                }
                Step::Enter((part, _)) => {
                    let (head, children) = self.cx.node(part);
                    walk.open_with((part, head), children, head);
                }
                Step::Leave((part, head)) => {
                    let lifetimes = SmallVec::from_slice(self.cx.lifetimes(part));
                    let made = self.cx.make(head, lifetimes.as_slice(), walk.results());
                    walk.finish(made);
                }
                Step::Done => return walk.result(),
            }
        }
    }

    /// A trait that a real type lacks has been reported already. A type's impls come before those of
    /// the associated types that it leaves open, and a trait's before its supertraits', which are its parts.
    #[cold]
    pub(crate) fn find_real_witnesses(&mut self, hidden: Hidden)
        requires { HasHidden self.old.cx hidden }
        ensures { Grows self.old.cx self.new.cx }
    {
        self.solve();
        let Some(span) = self.cx.hidden_span() else {
            return;
        };
        for owner in wholes_first(self.cx.items(), self.cx.own_id()) {
            if !self.cx.has_reported() && !self.has_real_witness(owner) {
                self.search_real_witness(span, hidden, owner);
            }
        }
    }

    fn has_real_witness(&self, owner: ItemId) -> bool {
        self.cx.real_witnesses().iter().any(|it| it.0 == owner)
    }

    /// The witness's parts are those of the impl's parts in turn.
    fn search_real_witness(&mut self, span: Span, hidden: Hidden, owner: ItemId)
        requires { HasHidden self.old.cx hidden }
        ensures { Grows self.old.cx self.new.cx }
    {
        let Some(bound) = self.real_bound(span, hidden, owner) else {
            return self.cx.note_flaw();
        };
        let mut routes = SmallVec::new();
        routes.push((owner, self.require(span, bound)));

        for _ in 0..limits::MAX_RETURNED_ROUTES {
            self.solve();
            match routes.pop() {
                Some(route) if !self.cx.has_reported() => {
                    self.follow_route(span, hidden, route, &mut routes)
                }
                _ => return,
            }
        }
        self.report(span, Error::Unsupported(Feature::TwoWitnesses));
    }

    /// An impl's header, with the real types in it.
    fn real_bound(&mut self, span: Span, hidden: Hidden, owner: ItemId) -> Option<Ty>
        requires { HasHidden self.old.cx hidden }
        ensures {
            Grows self.old.cx self.new.cx
            × IfSome result (λ it. HasTy self.new.cx it × HasImpl self.new.cx owner)
        }
    {
        if !self.cx.is_impl(owner) {
            return None;
        }
        self.cx.note_read(owner);
        let (item, promised) = self.cx.impl_of(owner);
        let bound = self.own_type(span, item, promised.implements()?);
        Some(self.revealed(hidden, bound))
    }

    /// An impl stands for the first witness that reaches it. Any other has to have the same associated types.
    fn follow_route(&mut self, span: Span, hidden: Hidden, route: Route, more: &mut SmallVec<Route>)
        requires has { HasHidden self.old.cx hidden × HasTy self.old.cx route.1 }
        requires routes { All (λ it. HasTy self.old.cx it.1) more.old }
        ensures { Grows self.old.cx self.new.cx × All (λ it. HasTy self.new.cx it.1) more.new }
    {
        let (owner, witness) = route;
        if !self.is_new_route(span, hidden, route) {
            return;
        }
        let Some(bound) = self.real_bound(span, hidden, owner) else {
            return self.cx.note_flaw();
        };
        self.cx.add_real_witness(owner, witness);
        self.require_bindings(span, witness, bound);

        let (item, promised) = self.cx.impl_of(owner);
        for &(index, declared) in promised.witnesses() {
            if !item.table().has(declared) {
                return self.cx.note_flaw();
            }
            let part = self.own_type(span, item, declared);
            self.follow_part(span, hidden, route, index, part, more);
        }
    }

    fn is_new_route(&mut self, span: Span, hidden: Hidden, route: Route) -> bool
        requires { HasHidden self.old.cx hidden × HasTy self.old.cx route.1 }
        ensures { Grows self.old.cx self.new.cx }
    {
        let (owner, witness) = route;
        let Some(real) = self.real_of(hidden, Head::Impl(owner)) else {
            self.cx.note_flaw();
            return false;
        };
        if !self.has_real_witness(owner) {
            self.expect(span, witness, real);
            return true;
        }
        self.has_associated_type(self.cx.items().implemented_by(owner))
            && !self.cx.are_equal(witness, real)
    }

    fn require_bindings(&mut self, span: Span, witness: Ty, bound: Ty)
        requires { HasTy self.old.cx witness × HasTy self.old.cx bound }
        ensures { Grows self.old.cx self.new.cx }
    {
        for &part in SmallVec::from_slice(self.cx.children(bound)).as_slice() {
            if let (Head::Binding(index), &[ty]) = self.cx.node(part) {
                self.cx.add_goal(span, Goal::Part { witness, index, ty });
            }
        }
    }

    /// `promised` is the impl's part at this index. Callers take its associated types for the real part's.
    fn follow_part(
        &mut self,
        span: Span,
        hidden: Hidden,
        route: Route,
        index: u32,
        promised: Ty,
        more: &mut SmallVec<Route>,
    )
        requires has {
            HasHidden self.old.cx hidden × HasTy self.old.cx route.1 × HasTy self.old.cx promised
        }
        requires routes { All (λ it. HasTy self.old.cx it.1) more.old }
        ensures { Grows self.old.cx self.new.cx × All (λ it. HasTy self.new.cx it.1) more.new }
    {
        let (owner, witness) = route;
        if let Head::Impl(inner) = self.cx.head(promised)
            && self.is_hidden(promised)
        {
            more.push((inner, self.part_of_witness(span, witness, index)));
        } else if self.fixes_all(owner, index) != Some(true) {
            let (real, expected) = (
                self.part_of_witness(span, witness, index),
                self.revealed(hidden, promised),
            );
            self.solve();
            if !self.cx.unify(real, expected) {
                self.report(span, Error::Unsupported(Feature::TwoWitnesses));
            }
        }
    }

    /// Whether the impl's trait says what each associated type of this part is.
    fn fixes_all(&self, owner: ItemId, index: u32) -> Option<bool> {
        let items = self.cx.items();
        let whole = items.find(items.implemented_by(owner)?)?;
        let &Part::Witness(bound) = parts_of(whole).get(index as usize)? else {
            return None;
        };
        let declared = items.find(trait_at(whole, bound)?)?;

        let parts = parts_of(declared);
        for position in 1..parts.len() {
            let is_fixed = match parts[position] {
                Part::Type(_) => binds(whole, bound, position),
                Part::Witness(inner) => !self.has_associated_type(trait_at(declared, inner)),
                Part::Family(_) => false,
            };
            if !is_fixed {
                return Some(false);
            }
        }
        Some(true)
    }

    fn has_associated_type(&self, trait_id: Option<ItemId>) -> bool {
        matches!(trait_id, Some(id) if self.cx.scope().has_associated_type(id))
    }

    fn part_of_witness(&mut self, span: Span, witness: Ty, index: u32) -> Ty
        requires { HasTy self.old.cx witness }
        ensures { Makes self.old.cx self.new.cx result }
    {
        let ty = self.fresh();
        self.cx.add_goal(span, Goal::Part { witness, index, ty });
        ty
    }
}

/// The impls of each type that a function returns, with each trait before its supertraits.
fn wholes_first(items: &Items, function: ItemId) -> Vec<ItemId> {
    let mut all = Vec::new();
    for ty in items.returned_types(function) {
        let mut impls = items.impls_of_returned(ty);
        impls.reverse();
        all.append(&mut impls);
    }
    all
}

fn output_in(table: &Table, header: Option<Ty>) -> Option<Ty>
    requires { HasAny table.now header }
    ensures { HasAny table.now result }
{
    let binding = *table.children_at(header?).get(1)?;
    Some(*table.children_at(binding).first()?)
}

fn trait_at(item: &Item, bound: Ty) -> Option<ItemId> {
    if !item.table().has(bound) {
        return None;
    }
    trait_in(item.table(), bound)
}

fn binds(item: &Item, bound: Ty, position: usize) -> bool {
    let table = item.table();
    if !table.has(bound) {
        return false;
    }
    for &part in table.children_at(bound) {
        if matches!(table.head_at(part), Head::Binding(index) if index as usize == position) {
            return true;
        }
    }
    false
}
