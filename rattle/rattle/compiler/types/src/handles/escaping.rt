// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which written bounds like `T: 'a` let a function put `T` in a `dyn`.

use super::{HeadRef, ItemRef, KindRef, OwnerRef, ParameterRef, TraitRef, TypeRef};
use crate::{DropUse, Head, LangItem, Lifetime, Origin, Outlives, Visibility};

impl<'a> ItemRef<'a> {
    /// Each `T: 'a` under which it may keep `T`'s methods, as in a `dyn`. That leaves out one that only
    /// allows a reference like `&'a T`, and one whose `'a` may have ended.
    pub fn escaping_types(self) -> Vec<(TypeRef<'a>, Lifetime)> {
        let mut escaping = Vec::new();
        for (ty, lifetime) in self.lasting_types() {
            if self.lets_escape(ty, lifetime) && self.maker_lets_escape(ty) {
                escaping.push((ty, lifetime));
            }
        }
        escaping
    }

    /// Whether it is or implements a method that has no `T: 'a` in its trait. Then its callers know of none,
    /// so one in its impl's header can't make its own bounds last.
    pub fn has_brief_bounds(self) -> bool {
        if let KindRef::Function(function) = self.kind()
            && let Some(declared) = function.in_its_trait()
        {
            return declared.item().lasting_types().is_empty();
        }
        false
    }

    /// Whether a bound with no variable holds forever. `is_own` says that it is a method's own.
    ///
    /// `Self::Item: Drop` has none at some impls, but a caller knows only the trait, and gives it for the call.
    pub fn lets_fixed_bound_last(self, is_own: bool) -> bool {
        match self.maker() {
            Some(maker) => !maker.has_varying_bounds(),
            None => !is_own || !self.has_varying_bounds(),
        }
    }

    /// Whether it is or implements a method whose own bounds name one of its trait's arguments.
    fn has_varying_bounds(self) -> bool {
        !self.varying_bounds().is_empty()
    }

    /// The index of each such bound among its parameters.
    pub fn varying_bounds(self) -> Vec<usize> {
        let (mut found, mut index) = (Vec::new(), self.generics().inherited() as usize);
        if let KindRef::Function(function) = self.kind()
            && let Some(declared) = function.in_its_trait()
            && let OwnerRef::Trait(of, _) = declared.owner()
        {
            let lifetimes = of.item().generics().lifetime_count();
            let inherited = declared.item().generics().inherited();
            for parameter in declared.item().parameters().iter().skip(inherited as usize) {
                if let ParameterRef::Witness(bound) = parameter
                    && has_argument_below(bound.ty, lifetimes, inherited)
                {
                    found.push(index);
                }
                index = index.saturating_add(1);
            }
        }
        found
    }

    /// For a closure's method, the function that the closure is in.
    fn maker(self) -> Option<ItemRef<'a>> {
        if let KindRef::Function(method) = self.kind()
            && method.is_of_closure()
            && let Visibility::Within(id) = self.get().visibility()
        {
            return self.items().find(id);
        }
        None
    }

    /// Those of its lifetimes that are said to outlive this one, which is among them.
    pub fn lifetimes_outliving(self, shorter: Lifetime) -> Vec<Lifetime> {
        let mut found = vec![shorter, Lifetime::Static];
        for bound in self.generics().outlives() {
            if let Outlives::Lifetime { longer, .. } = bound
                && count_of(&outlived_by(self, *longer), shorter) > 0
            {
                found.push(*longer);
            }
        }
        found
    }

    /// The types that its header says or implies to outlive this lifetime.
    pub fn types_outliving(self, shorter: Lifetime) -> Vec<TypeRef<'a>> {
        let (mut known, mut found) = (self.lasting_types(), Vec::new());
        if let KindRef::Function(function) = self.kind() {
            for it in function.outliving_in_call() {
                known.push((it.ty, it.lifetime));
            }
            known.append(&mut function.outliving_in_witness());
        }

        let longer = self.lifetimes_outliving(shorter);
        for (ty, lifetime) in known {
            if count_of(&longer, lifetime) > 0 {
                found.push(ty);
            }
        }
        found
    }

    fn lets_escape(self, ty: TypeRef<'a>, lifetime: Lifetime) -> bool {
        self.may_keep_code(lifetime)
            || !self.may_borrow(ty, lifetime)
            || self.may_change_threads(ty)
    }

    /// A closure has its function's bounds, so it can't take them further.
    fn maker_lets_escape(self, ty: TypeRef<'a>) -> bool {
        if let Some(maker) = self.maker() {
            for (other, lifetime) in maker.lasting_types() {
                if other.head() == ty.head() && maker.lets_escape(other, lifetime) {
                    return true;
                }
            }
            return false;
        }
        true
    }

    /// In a `Drop` impl's method, the type parameter that a witness is for, if it ignores or only drops that.
    pub fn dangling_subject(self, witness: u32) -> Option<(u32, DropUse)> {
        if let ParameterRef::Witness(bound) = self.parameters().get(witness as usize)?
            && let Head::Parameter(subject) = bound.subject.head()
        {
            return Some((subject, self.dangling_use(subject)?));
        }
        None
    }

    /// The type whose written or derived `drop` this is.
    pub(super) fn dropped_type(self) -> Option<TypeRef<'a>> {
        if let KindRef::Function(function) = self.kind()
            && let OwnerRef::Impl(owner) = function.owner()
            && owner.trait_of()?.item().lang() == Some(LangItem::Drop)
            && matches!(owner.get().origin(), Origin::Written | Origin::Derived)
            && !function.get().is_foreign()
        {
            return Some(owner.self_ty());
        }
        None
    }

    /// The lifetimes that may have ended when a `Drop` impl's method runs, since dropping ignores them.
    pub fn dangling_lifetimes(self) -> Vec<u32> {
        let mut dangling = Vec::new();
        let KindRef::Function(function) = self.kind() else {
            return dangling;
        };
        let OwnerRef::Impl(owner) = function.owner() else {
            return dangling;
        };
        if !owner
            .trait_of()
            .is_some_and(|of| of.item().lang() == Some(LangItem::Drop))
        {
            return dangling;
        }

        let (head, lifetimes) = (owner.self_ty().head_ref(), owner.self_ty().lifetimes());
        for position in 0..lifetimes.len() {
            let is_ignored = match &head {
                HeadRef::Named(it) =>
                    matches!(it.get().drop_uses().get(position), Some(DropUse::Ignores)),
                other => matches!(other, HeadRef::Plain(Head::Reference(_))),
            };
            if is_ignored
                && let Some(Lifetime::Declared(index)) = lifetimes.get(position)
            {
                dangling.push(*index);
            }
        }
        dangling
    }

    /// Whether it is declared `Send` or `Sync`. Then a reference to it may go to a task or a thread.
    fn may_change_threads(self, ty: TypeRef<'a>) -> bool {
        for parameter in self.parameters() {
            if let ParameterRef::Witness(bound) = parameter
                && matches!(
                    bound.of.item().lang(),
                    Some(LangItem::Send | LangItem::Sync)
                )
                && bound.subject.is(ty)
            {
                return true;
            }
        }
        false
    }

    /// Whether its header has the lifetime around that type, or gives it to a trait.
    fn may_borrow(self, ty: TypeRef<'a>, lifetime: Lifetime) -> bool {
        for outer in self.types() {
            if count_of(outer.lifetimes(), lifetime) > 0
                && (trait_in(outer).is_some() || has_part(outer, ty))
            {
                return true;
            }
        }
        false
    }

    /// Whether its header has this lifetime, or a shorter one, other than as a plain reference's.
    fn may_keep_code(self, lifetime: Lifetime) -> bool {
        let mut types = self.types();
        if let KindRef::Function(function) = self.kind()
            && let OwnerRef::Impl(owner) = function.owner()
        {
            types.append(&mut owner.item().types());
        }

        for shorter in outlived_by(self, lifetime) {
            if shorter == Lifetime::Static || may_hold(&types, shorter) {
                return true;
            }
        }
        false
    }
}

fn has_part(outer: TypeRef<'_>, ty: TypeRef<'_>) -> bool {
    let mut parts = outer.parts();
    while let Some(part) = parts.next() {
        if part.is(ty) {
            return true;
        }
    }
    false
}

/// With the lifetime itself.
pub(super) fn outlived_by(item: ItemRef<'_>, lifetime: Lifetime) -> Vec<Lifetime> {
    let (mut found, mut next) = (vec![lifetime], 0usize);
    while next < found.len() {
        let known = found[next];
        next += 1;
        for bound in item.generics().outlives() {
            if let Outlives::Lifetime { longer, shorter } = bound
                && *longer == known
                && count_of(&found, *shorter) == 0
            {
                found.push(*shorter);
            }
        }
    }
    found
}

/// A trait's argument counts only if the trait's own header could hold code for it.
fn may_hold(types: &[TypeRef<'_>], lifetime: Lifetime) -> bool {
    for ty in types {
        let holds = match trait_in(*ty) {
            Some(of) => trait_may_hold(of, ty.lifetimes(), lifetime),
            None => is_kept_in(&[*ty], lifetime),
        };
        if holds {
            return true;
        }
    }
    false
}

fn trait_in<'a>(ty: TypeRef<'a>) -> Option<TraitRef<'a>> {
    let Head::Bound { trait_id, .. } = ty.head() else {
        return None;
    };
    match ty.item().items().find(trait_id)?.kind() {
        KindRef::Trait(of) => Some(of),
        _ => None,
    }
}

fn trait_may_hold(of: TraitRef<'_>, arguments: &[Lifetime], lifetime: Lifetime) -> bool {
    let (mut all, mut others) = (of.item().types(), Vec::new());
    for method in of.methods() {
        all.append(&mut method.item().types());
    }
    for ty in all {
        if !matches!(ty.head(), Head::Bound { trait_id, .. } if trait_id == of.id()) {
            others.push(ty);
        }
    }

    for index in 0..of.item().generics().lifetime_count() {
        if arguments.get(index as usize) == Some(&lifetime)
            && is_kept_in(&others, Lifetime::Declared(index))
        {
            return true;
        }
    }
    false
}

/// Whether a type has one of an item's first lifetimes or parameters.
fn has_argument_below(ty: TypeRef<'_>, lifetimes: u32, parameters: u32) -> bool {
    let mut walk = ty.parts();
    while let Some(part) = walk.next() {
        if matches!(part.head(), Head::Parameter(index) if index < parameters) {
            return true;
        }
        for &lifetime in part.lifetimes() {
            if matches!(lifetime, Lifetime::Declared(index) if index < lifetimes) {
                return true;
            }
        }
    }
    false
}

/// It doesn't look at their parts.
fn is_kept_in(types: &[TypeRef<'_>], lifetime: Lifetime) -> bool {
    for ty in types {
        let is_reference = match ty.head_ref() {
            HeadRef::Named(it) => matches!(
                it.item().lang(),
                Some(LangItem::RefSlice | LangItem::MutSlice | LangItem::RefStr)
            ),
            other => matches!(other, HeadRef::Plain(Head::Reference(_))),
        };
        if !is_reference && count_of(ty.lifetimes(), lifetime) > 0 {
            return true;
        }
    }
    false
}

pub(super) fn count_of(all: &[Lifetime], lifetime: Lifetime) -> usize {
    all.iter().filter(|it| **it == lifetime).count()
}
