// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which types an item's header says to outlive a lifetime.
//!
//! `&'a [T]` implies `T: 'a`, and so does a struct that has such a field. The borrow checker asks that
//! of whoever uses the item, so its contract may assume it.

mod calls;
mod closures;
mod families;
pub(super) mod pointed;
mod static_self;

use super::escaping::{count_of, outlived_by};
use super::{
    BoundRef, FunctionRef, HeadRef, ItemRef, KindRef, OwnerRef, ParameterRef, PartRef,
    TraitImplRef, TraitRef, TypeRef,
};
use crate::{DropUse, Head, LangItem, Lifetime, Origin, Outlives};
pub use calls::{Reading, Related, related_by_call};
use closures::{add_implied_by_result, add_invariant_lifetimes};
use families::{implied_by_default, implied_by_families};

/// A `T: 'a` that each call has to show.
#[derive(Clone, Copy)]
pub struct Outliving<'a> {
    pub ty: TypeRef<'a>,
    pub lifetime: Lifetime,
    /// It comes from a method's `&'a self`.
    pub is_of_receiver: bool,
}

impl<'a> ItemRef<'a> {
    /// Each written `T: 'a` whose `'a` can't have ended. If it may have, the lifetimes that it outlives take
    /// its place.
    pub fn lasting_types(self) -> Vec<(TypeRef<'a>, Lifetime)> {
        let (dangling, mut lasting) = (self.dangling_lifetimes(), Vec::new());
        for (ty, lifetime) in self.outliving_types() {
            if is_among(lifetime, &dangling) {
                for shorter in outlived_by(self, lifetime) {
                    if !is_among(shorter, &dangling) {
                        lasting.push((ty, shorter));
                    }
                }
            } else if !matches!(self.kind(), KindRef::Function(it) if is_loose_copy(it, lifetime)) {
                lasting.push((ty, lifetime));
            }
        }
        lasting
    }

    /// For a future or a returned `impl Trait`, one of their impls or methods, or the function that returns one:
    /// that function.
    pub fn hiding_function(self) -> Option<FunctionRef<'a>> {
        match self.kind() {
            KindRef::Type(it) => returning(self, it.get().origin()),
            KindRef::Impl(it) => returning(self, origin_of(it.self_ty())),
            KindRef::Function(it) if it.get().is_async() || it.gives_a_future() => Some(it),
            KindRef::Function(it) if let OwnerRef::Impl(owner) = it.owner() => returning(
                self,
                origin_of(owner.self_ty()),
            ),
            _ => None,
        }
    }
}

impl<'a> super::DataRef<'a> {
    /// Whether it is a closure, and this lifetime is its function's. Its captures are parameters of their own.
    pub fn outlasts_lifetime(self, index: u32) -> bool {
        self.captured().is_some_and(|all| !lifetimes_in(all).contains(&Lifetime::Declared(index)))
    }

    /// The same for a type parameter or a witness.
    pub fn outlasts_parameter(self, index: u32) -> bool {
        let Some(all) = self.captured() else {
            return false;
        };
        for ty in &all {
            let mut walk = ty.parts();
            while let Some(part) = walk.next() {
                if part.head() == Head::Parameter(index) {
                    return false;
                }
            }
        }
        true
    }

    fn captured(self) -> Option<Vec<TypeRef<'a>>> {
        if !matches!(self.get().origin(), Origin::Closure(_)) {
            return None;
        }
        let mut all = Vec::new();
        for (_, fields) in &self.variants() {
            all.extend_from_slice(fields);
        }
        Some(all)
    }
}

impl<'a> TraitRef<'a> {
    /// Whether it is one that closures have, such as `Fn`.
    pub fn is_for_calls(self) -> bool {
        matches!(
            self.item().lang(),
            Some(LangItem::Fn | LangItem::FnMut | LangItem::FnOnce | LangItem::DynFnOnce)
        )
    }

    /// Whether one of its methods assumes that `Self` outlives a lifetime.
    pub fn lends(self) -> bool {
        for method in self.methods() {
            if !method.outlived_by_self().is_empty() {
                return true;
            }
        }
        false
    }

    /// Whether it or one of its supertraits says `Self: 'static`.
    fn is_for_static_types(self) -> bool {
        let (mut seen, mut pending) = (Vec::new(), vec![self]);
        while let Some(next) = pending.pop() {
            if seen.contains(&next.id()) {
                continue;
            }
            seen.push(next.id());

            for (ty, lifetime) in next.item().outliving_types() {
                if lifetime == Lifetime::Static && ty.head() == Head::Parameter(0) {
                    return true;
                }
            }
            for part in next.parts() {
                if let PartRef::Witness(bound) = part
                    && bound.subject.head() == Head::Parameter(0)
                {
                    pending.push(bound.of);
                }
            }
        }
        false
    }
}

impl<'a> BoundRef<'a> {
    /// What `for<'r>` implies. It leaves out the `'r` of `Fn(&'r T)` if nothing else has it.
    pub fn outliving(self) -> Vec<(TypeRef<'a>, Lifetime)> {
        let (all, mut types, mut found) = (lifetimes_in(vec![self.ty]), Vec::new(), Vec::new());
        for ty in self.ty.children() {
            if ty.head() == Head::Tuple && self.of.is_for_calls() {
                for parameter in ty.children() {
                    types.push(without_lone_reference(parameter, &all));
                }
            } else {
                types.push(ty);
            }
        }

        for (ty, lifetime) in implied_by(types) {
            if let Lifetime::HigherRanked { .. } = lifetime {
                found.push((ty, lifetime));
            }
        }
        found
    }
}

impl<'a> FunctionRef<'a> {
    /// Whether it is a closure's method that has no use for this lifetime of its function.
    pub fn ignores_lifetime(self, index: u32) -> bool {
        is_loose_copy(self, Lifetime::Declared(index))
    }

    /// Whether its header has this lifetime only on one parameter's reference, so that its body can shorten it.
    pub fn has_once(self, index: u32) -> bool {
        let own = Lifetime::Declared(index);
        for parameter in self.signature().parameters() {
            if matches!(referent(parameter), Some((_, lifetime)) if lifetime == own) {
                return count_of(&mentioned_by(self), own) == 1;
            }
        }
        false
    }

    /// Whether it is a trait's method or an impl of one.
    pub fn is_method(self) -> bool {
        match self.owner() {
            OwnerRef::Trait(..) => true,
            OwnerRef::Impl(owner) => owner.with_trait().is_some(),
            _ => false,
        }
    }

    /// For the method of a trait such as `Fn`, or of an impl of one, the tuple of what it is called with.
    pub fn called_with(self) -> Option<TypeRef<'a>> {
        let of = match self.owner() {
            OwnerRef::Trait(of, _) => of,
            OwnerRef::Impl(owner) => owner.trait_of()?,
            _ => return None,
        };
        let tuple = self.ty().children_list().as_slice().get(2).copied();
        tuple.filter(|_| of.is_for_calls())
    }

    /// Whether it is a method of a closure.
    pub fn is_of_closure(self) -> bool {
        match self.owner() {
            OwnerRef::Impl(owner) => matches!(origin_of(owner.self_ty()), Origin::Closure(_)),
            _ => false,
        }
    }

    /// The indexes of the lifetimes that are picked with its bounds.
    pub fn picked_lifetimes(self) -> Vec<usize> {
        let (mentioned, mut all) = (lifetimes_in(bounds_of(self)), Vec::new());
        for index in 0..self.item().generics().lifetimes().len() {
            if mentioned.iter().any(|it| {
                matches!(*it, Lifetime::Declared(at) if at as usize == index)
                    && is_own_lifetime(self, *it)
            }) {
                all.push(index);
            }
        }
        all
    }

    /// Whether this is one of a method's own lifetimes that a bound mentions.
    pub fn is_picked_with_bounds(self, lifetime: Lifetime) -> bool {
        is_own_lifetime(self, lifetime) && lifetimes_in(bounds_of(self)).contains(&lifetime)
    }

    /// A method has only its receiver's, and those on its own lifetimes.
    pub fn outliving_in_call(self) -> Vec<Outliving<'a>> {
        let (mut types, mut found) = (lasting_parameters(self), Vec::new());
        if self.is_method()
            && let Some((ty, lifetime)) = lent_receiver(self)
        {
            found.push(Outliving {
                ty,
                lifetime,
                is_of_receiver: true,
            });
            types = with_first(ty, &types);
        }

        types.push(self.signature().output);
        let mut known = implied_by(types);
        known.append(&mut implied_by_default(self).unwrap_or(Vec::new()));
        known.append(&mut self.item().outliving_types());
        for (ty, lifetime) in known {
            let is_of_call = self.is_of_closure() || is_own_lifetime(self, lifetime);
            if !self.is_method() || is_of_call && !has_own_parameter(self, ty) {
                found.push(Outliving {
                    ty,
                    lifetime,
                    is_of_receiver: false,
                });
            }
        }
        found
    }

    /// Those on a method's own type parameters, each by its index.
    pub fn outliving_parameters(self) -> Vec<(u32, Lifetime)> {
        let (generics, mut found) = (self.item().generics(), Vec::new());
        if !self.is_method() || generics.parameters().len() <= generics.inherited() as usize {
            return found;
        }

        let mut known = implied_by_signature(self);
        known.append(&mut self.item().outliving_types());
        for (ty, lifetime) in known {
            let mut parts = vec![ty];
            for outer in well_formed_parts(vec![ty]) {
                push_children(&mut parts, outer);
            }
            for part in parts {
                if let Head::Parameter(index) = part.head()
                    && index >= generics.inherited()
                    && is_own_lifetime(self, lifetime)
                    && !self.is_picked_with_bounds(lifetime)
                {
                    found.push((index, lifetime));
                }
            }
        }
        found
    }

    /// Whether this is one of a method's own type parameters, which its trait declares `'static`, perhaps by a bound.
    pub fn has_static_parameter(self, index: u32) -> bool {
        let (true, Some(own)) = (
            self.is_method(),
            index.checked_sub(self.item().generics().inherited()),
        ) else {
            return false;
        };
        let mut declared = self.item();
        if let OwnerRef::Impl(owner) = self.owner()
            && let Some(of) = owner.trait_of()
        {
            for method in of.methods() {
                if method.item().name() == self.item().name() {
                    declared = method.item();
                }
            }
        }

        let parameter = Head::Parameter(declared.generics().inherited().saturating_add(own));
        for (ty, lifetime) in declared.outliving_types() {
            if lifetime == Lifetime::Static && ty.head() == parameter {
                return true;
            }
        }
        for other in declared.parameters() {
            if let ParameterRef::Witness(bound) = other
                && bound.subject.head() == parameter
                && bound.of.is_for_static_types()
            {
                return true;
            }
        }
        false
    }

    /// A method's others, which whoever makes its witness shows.
    pub fn outliving_in_witness(self) -> Vec<(TypeRef<'a>, Lifetime)> {
        let mut found = match self.owner() {
            OwnerRef::Trait(..) => Vec::new(),
            OwnerRef::Impl(owner) if let Some(it) = owner.with_trait() => implied_by_header(
                it, self,
            ),
            _ => return Vec::new(),
        };
        for (ty, lifetime) in self.item().lasting_types() {
            if !is_own_lifetime(self, lifetime) && !has_own_parameter(self, ty) {
                found.push((ty, lifetime));
            }
        }
        found
    }

    /// For a trait's method, each lifetime that it assumes `Self` to outlive.
    pub fn outlived_by_self(self) -> Vec<Lifetime> {
        let mut lifetimes = Vec::new();
        for it in self.outliving_in_call() {
            if it.ty.head() == Head::Parameter(0) {
                lifetimes.push(it.lifetime);
            }
        }
        lifetimes
    }

    /// For a method of a trait's impl, the pairs of lifetimes in which the impl's header implies that the
    /// second outlives the first, or its trait's `where Self: 'static` does. Any other function has those of its
    /// signature among its generics.
    pub fn lifetimes_implied_by_impl(self) -> Vec<(Lifetime, Lifetime)> {
        match self.owner() {
            OwnerRef::Impl(owner) if let Some(it) = owner.with_trait() => {
                let mut pairs = lifetimes_implied_by(it);
                static_self::add_static_lifetimes(&mut pairs, self, it.bound.subject);
                pairs
            }
            _ => Vec::new(),
        }
    }
}

/// A drop assumes nothing of a lifetime that may have ended.
fn lifetimes_implied_by(it: TraitImplRef<'_>) -> Vec<(Lifetime, Lifetime)> {
    let (subject, mut kept) = (it.bound.subject, Vec::new());
    let is_drop = it.bound.of.item().lang() == Some(LangItem::Drop);
    for (shorter, longer) in lifetimes_related_by(it.bound) {
        if !is_drop
            || !(is_ignored_by_drop(subject, shorter) || is_ignored_by_drop(subject, longer))
        {
            kept.push((shorter, longer));
        }
    }
    kept
}

/// A future and a returned `impl Trait` have their function's instead. A closure needs none for a
/// reference that it captures, which its body can shorten.
fn lifetimes_related_by(bound: BoundRef<'_>) -> Vec<(Lifetime, Lifetime)> {
    let (origin, mut types, mut pairs) = (origin_of(bound.subject), Vec::new(), Vec::new());
    if !matches!(origin, Origin::Coroutine(_) | Origin::Opaque(_)) {
        push_children(&mut types, bound.ty);
    }

    for ty in well_formed_parts(types) {
        if matches!(origin_of(ty), Origin::Written) {
            add_required_lifetimes(&mut pairs, ty);
        }
        if !matches!(
            (origin, ty.head()),
            (Origin::Closure(_), Head::Reference(_))
        ) {
            for (longer, shorter) in required_by(ty) {
                add_lifetimes_in(&mut pairs, shorter, longer);
                if matches!(origin, Origin::Closure(_)) && !is_ignored_by_drop(ty, shorter) {
                    add_lifetimes_of_code(&mut pairs, shorter, longer);
                }
            }
        }
    }
    if matches!(origin, Origin::Closure(_)) && bound.of.item().lang() != Some(LangItem::Drop) {
        add_invariant_lifetimes(&mut pairs, bound.ty);
    }
    pairs
}

/// The pairs in which a signature implies that the second outlives the first.
pub(super) fn lifetimes_implied_by_signature(
    function: FunctionRef<'_>,
) -> Vec<(Lifetime, Lifetime)> {
    let mut types = lasting_parameters(function);
    types.push(function.signature().output);
    lifetimes_implied_by_types(types)
}

fn lifetimes_implied_by_types(types: Vec<TypeRef<'_>>) -> Vec<(Lifetime, Lifetime)> {
    let mut pairs = Vec::new();
    for ty in well_formed_parts(types) {
        if matches!(origin_of(ty), Origin::Written) {
            add_required_lifetimes(&mut pairs, ty);
            for (longer, shorter) in required_by(ty) {
                add_lifetimes_in(&mut pairs, shorter, longer);
            }
        }
    }
    pairs
}

/// The same, with those of a reference whose lifetime the header has just once.
pub(super) fn lifetimes_implied_by_all_types(
    function: FunctionRef<'_>,
) -> Vec<(Lifetime, Lifetime)> {
    let mut types = Vec::new();
    push_children(&mut types, function.ty());
    lifetimes_implied_by_types(types)
}

/// Those of them that its named types require of their own lifetimes.
pub(super) fn lifetimes_required_by_signature(
    function: FunctionRef<'_>,
) -> Vec<(Lifetime, Lifetime)> {
    let (mut types, mut pairs) = (Vec::new(), Vec::new());
    push_children(&mut types, function.ty());
    for ty in well_formed_parts(types) {
        add_required_lifetimes(&mut pairs, ty);
    }
    pairs
}

fn origin_of(ty: TypeRef<'_>) -> Origin {
    match ty.head_ref() {
        HeadRef::Named(data) => data.get().origin(),
        _ => Origin::Written,
    }
}

/// Each `'b: 'a` of a named type, at the arguments that `ty` gives it.
fn add_required_lifetimes(pairs: &mut Vec<(Lifetime, Lifetime)>, ty: TypeRef<'_>) {
    let HeadRef::Named(data) = ty.head_ref() else {
        return;
    };
    for bound in data.item().generics().outlives() {
        if let Outlives::Lifetime {
            longer: Lifetime::Declared(longer),
            shorter: Lifetime::Declared(shorter),
        } = *bound
            && let Some(longer) = ty.lifetimes().get(longer as usize)
            && let Some(shorter) = ty.lifetimes().get(shorter as usize)
        {
            add_pair(pairs, *shorter, *longer);
        }
    }
}

/// A projection may ignore its arguments, so its lifetimes needn't outlive what it does.
fn add_lifetimes_in(pairs: &mut Vec<(Lifetime, Lifetime)>, shorter: Lifetime, longer: TypeRef<'_>) {
    for ty in well_formed_parts(vec![longer]) {
        for lifetime in ty.lifetimes() {
            add_pair(pairs, shorter, *lifetime);
        }
    }
}

/// Those in a `dyn` or a function pointer too. A drop assumes these, and a closure can't write them.
fn add_lifetimes_of_code(
    pairs: &mut Vec<(Lifetime, Lifetime)>,
    shorter: Lifetime,
    longer: TypeRef<'_>,
) {
    let mut pending = vec![longer];
    while let Some(ty) = pending.pop() {
        if !matches!(
            ty.head(),
            Head::Parameter(_)
                | Head::Impl(_)
                | Head::Part(_)
                | Head::DynTable
                | Head::BuiltIn(_)
                | Head::Apply(_)
        ) {
            for lifetime in ty.lifetimes() {
                add_pair(pairs, shorter, *lifetime);
            }
            push_children(&mut pending, ty);
        }
    }
}

fn add_pair(pairs: &mut Vec<(Lifetime, Lifetime)>, shorter: Lifetime, longer: Lifetime) {
    for known in pairs.as_slice() {
        if known.0 == shorter && known.1 == longer {
            return;
        }
    }
    if let (Lifetime::Declared(_), Lifetime::Declared(_)) = (shorter, longer)
        && shorter != longer
    {
        pairs.push((shorter, longer));
    }
}

/// Whether it is a closure's copy of its function's lifetime, which none of its other types or bounds has.
fn is_loose_copy(method: FunctionRef<'_>, lifetime: Lifetime) -> bool {
    if !method.is_of_closure()
        || lifetime == Lifetime::Static
        || lifetimes_in(bounds_of(method)).contains(&lifetime)
    {
        return false;
    }
    for bound in method.item().generics().outlives() {
        if matches!(bound, Outlives::Lifetime { longer, shorter } if *longer == lifetime || *shorter == lifetime)
        {
            return false;
        }
    }

    let own = match method.owner() {
        OwnerRef::Impl(owner) => Some(owner.self_ty().head()),
        _ => None,
    };
    let mut walk = method.ty().parts();
    while let Some(ty) = walk.next() {
        if Some(ty.head()) != own && count_of(ty.lifetimes(), lifetime) > 0 {
            return false;
        }
    }
    true
}

pub(super) fn is_own_lifetime(method: FunctionRef<'_>, lifetime: Lifetime) -> bool {
    let inherited = match method.owner() {
        OwnerRef::Trait(of, _) => of.item().generics().lifetimes().len(),
        OwnerRef::Impl(owner) => owner.item().generics().lifetimes().len(),
        _ => 0,
    };
    matches!(lifetime, Lifetime::Declared(index) if index as usize >= inherited)
}

fn has_own_parameter(method: FunctionRef<'_>, ty: TypeRef<'_>) -> bool {
    let (mut walk, inherited) = (ty.parts(), method.item().generics().inherited());
    while let Some(part) = walk.next() {
        if matches!(part.head(), Head::Parameter(index) if index >= inherited) {
            return true;
        }
    }
    false
}

/// A method's first parameter, if its trait has a `&self` there that a body can't shorten.
fn lent_receiver<'a>(method: FunctionRef<'a>) -> Option<(TypeRef<'a>, Lifetime)> {
    let declared = match method.owner() {
        OwnerRef::Impl(owner) => {
            let (methods, name) = (owner.trait_of()?.methods(), method.item().name());
            methods.iter().find(|it| it.item().name() == name).copied()?
        }
        _ => method,
    };
    let (receiver, own) = (
        declared.ty().children().nth(1)?,
        method.ty().children().nth(1)?,
    );
    if referent(receiver)?.0.head() != Head::Parameter(0)
        || !lasting_parameters(declared).first()?.is(receiver)
    {
        return None;
    }
    referent(own)
}

fn with_first<'a>(first: TypeRef<'a>, all: &[TypeRef<'a>]) -> Vec<TypeRef<'a>> {
    let mut types = vec![first];
    for ty in all.iter().skip(1) {
        types.push(*ty);
    }
    types
}

/// A slice counts.
fn is_reference(head: HeadRef<'_>) -> bool {
    match head {
        HeadRef::Named(it) => matches!(
            it.item().lang(),
            Some(
                LangItem::RefSlice
                    | LangItem::MutSlice
                    | LangItem::RefDyn
                    | LangItem::MutDyn
                    | LangItem::PinDyn
                    | LangItem::RustRefSlice
                    | LangItem::RustMutSlice
            )
        ),
        other => matches!(other, HeadRef::Plain(Head::Reference(_))),
    }
}

/// For a reference or a slice.
pub(super) fn referent<'a>(ty: TypeRef<'a>) -> Option<(TypeRef<'a>, Lifetime)> {
    match (ty.only_child(), ty.lifetimes()) {
        (Some(target), [lifetime]) if is_reference(ty.head_ref()) => Some((target, *lifetime)),
        _ => None,
    }
}

/// A body can shorten a parameter's reference if nothing else has its lifetime, so that one implies nothing.
fn without_lone_reference<'a>(ty: TypeRef<'a>, mentioned: &[Lifetime]) -> TypeRef<'a> {
    let Some((target, lifetime)) = referent(ty) else {
        return ty;
    };

    // `&'a dyn Trait` has it twice.
    let is_repeated = target.head() == Head::Dyn && count_of(target.lifetimes(), lifetime) == 1;
    let own = if is_repeated { 2 } else { 1 };
    if count_of(mentioned, lifetime) == own {
        target
    } else {
        ty
    }
}

/// A closure's are the fields of its tuple.
fn lasting_parameters<'a>(function: FunctionRef<'a>) -> Vec<TypeRef<'a>> {
    let (mentioned, mut types) = (mentioned_by(function), Vec::new());
    for ty in function.signature().parameters() {
        if ty.head() == Head::Tuple && function.is_of_closure() {
            for field in ty.children() {
                types.push(without_lone_reference(field, &mentioned));
            }
        } else {
            types.push(without_lone_reference(ty, &mentioned));
        }
    }
    types
}

fn implied_by_signature<'a>(function: FunctionRef<'a>) -> Vec<(TypeRef<'a>, Lifetime)> {
    let mut types = lasting_parameters(function);
    types.push(function.signature().output);
    implied_by(types)
}

fn bounds_of<'a>(function: FunctionRef<'a>) -> Vec<TypeRef<'a>> {
    let mut types = Vec::new();
    for parameter in function.item().parameters() {
        if let ParameterRef::Witness(bound) = parameter {
            types.push(bound.ty);
        }
    }
    types
}

/// A method's own result. An inherited default is passed the whole impl, so it has every method's.
fn results_needed_by<'a>(method: FunctionRef<'a>, it: TraitImplRef<'a>) -> Vec<TypeRef<'a>> {
    let (items, mut results) = (method.item().items(), vec![method.signature().output]);
    if items.get().inherited_default(method.id()).is_some() {
        for declared in it.bound.of.methods() {
            if let Some(member) = items.find(it.implementation.id().child(declared.item().name()))
                && let KindRef::Function(other) = member.kind()
            {
                results.push(other.signature().output);
            }
        }
    }
    results
}

/// Those of every written method, since one may call another. They matter only if the trait is given a reference.
fn bounds_of_methods<'a>(it: TraitImplRef<'a>) -> Vec<TypeRef<'a>> {
    let (mut has_reference, mut types) = (false, Vec::new());
    for ty in it.bound.ty.children() {
        has_reference |= referent(ty).is_some();
    }
    if !has_reference {
        return types;
    }

    let items = it.implementation.item().items();
    for &id in it.implementation.get().members() {
        if let Some(member) = items.find(id)
            && let KindRef::Function(method) = member.kind()
            && items.get().inherited_default(id).is_none()
        {
            types.append(&mut bounds_of(method));
        }
    }
    types
}

/// Each time that a header has a lifetime in a type, or says that it outlives another.
pub(super) fn mentioned_by(function: FunctionRef<'_>) -> Vec<Lifetime> {
    let mut types = bounds_of(function);
    types.push(function.ty());

    let mut all = lifetimes_in(types);
    for bound in function.item().generics().outlives() {
        if let Outlives::Lifetime { longer, .. } = bound {
            all.push(*longer);
        }
    }
    all
}

fn lifetimes_in(mut pending: Vec<TypeRef<'_>>) -> Vec<Lifetime> {
    let mut all = Vec::new();
    while let Some(ty) = pending.pop() {
        all.extend_from_slice(ty.lifetimes());
        push_children(&mut pending, ty);
    }
    all
}

/// A drop assumes nothing of a lifetime that may have ended. An opaque type's impls have its function's generics.
fn implied_by_header<'a>(
    it: TraitImplRef<'a>,
    method: FunctionRef<'a>,
) -> Vec<(TypeRef<'a>, Lifetime)> {
    if let Some(function) = it.implementation.item().hiding_function() {
        return implied_by_signature(function);
    }

    let mut fixed = bounds_of_methods(it);
    fixed.append(&mut results_needed_by(method, it));
    let mut mentioned = lifetimes_in(fixed);
    let (mut types, mut implied) = (Vec::new(), Vec::new());
    for ty in it.implementation.item().types() {
        mentioned.extend_from_slice(ty.lifetimes());
    }
    for ty in it.bound.ty.children() {
        types.push(without_lone_reference(ty, &mentioned));
    }

    let is_drop = it.bound.of.item().lang() == Some(LangItem::Drop);
    for (ty, lifetime) in implied_by(types) {
        if !is_drop || !is_ignored_by_drop(it.bound.subject, lifetime) {
            implied.push((ty, lifetime));
        }
    }
    if method.is_of_closure() {
        add_implied_by_result(&mut implied, method);
    }
    implied
}

/// The function that returns a type with this origin, if that is opaque.
fn returning<'a>(item: ItemRef<'a>, origin: Origin) -> Option<FunctionRef<'a>> {
    if let Origin::Coroutine(id) | Origin::Opaque(id) = origin
        && let KindRef::Function(function) = item.items().find(id)?.kind()
    {
        return Some(function);
    }
    None
}

fn is_ignored_by_drop(ty: TypeRef<'_>, lifetime: Lifetime) -> bool {
    let HeadRef::Named(data) = ty.head_ref() else {
        return true;
    };
    for position in 0..ty.lifetimes().len() {
        if let (Some(own), Some(DropUse::Ignores)) = (
            ty.lifetimes().get(position),
            data.get().drop_uses().get(position),
        )
            && *own == lifetime
        {
            return true;
        }
    }
    false
}

/// Each type in these that has to outlive a lifetime.
fn implied_by<'a>(types: Vec<TypeRef<'a>>) -> Vec<(TypeRef<'a>, Lifetime)> {
    let mut implied = implied_by_families(&types);
    for ty in well_formed_parts(types) {
        implied.append(&mut required_by(ty));
    }
    implied
}

/// The parts of these that are well formed if they are. The parts of a function's type and of a projection imply nothing.
fn well_formed_parts<'a>(mut pending: Vec<TypeRef<'a>>) -> Vec<TypeRef<'a>> {
    let mut parts = Vec::new();
    while let Some(ty) = pending.pop() {
        if has_well_formed_parts(ty.head()) {
            parts.push(ty);
            push_children(&mut pending, ty);
        }
    }
    parts
}

fn has_well_formed_parts(head: Head) -> bool {
    matches!(
        head,
        Head::Reference(_)
            | Head::Named(_)
            | Head::Array
            | Head::MaybeUninit
            | Head::Pointer { .. }
            | Head::Tuple
    )
}

/// Each argument that has to outlive a lifetime.
fn required_by<'a>(ty: TypeRef<'a>) -> Vec<(TypeRef<'a>, Lifetime)> {
    let mut required = Vec::new();
    match ty.head_ref() {
        HeadRef::Plain(Head::Reference(_)) => {
            if let (Some(target), [lifetime]) = (ty.only_child(), ty.lifetimes()) {
                required.push((target, *lifetime));
            }
        }
        // Nothing ties a closure's copies of its function's lifetimes to those.
        HeadRef::Named(data) if matches!(data.get().origin(), Origin::Closure(_)) => {}
        HeadRef::Named(data) => add_required(&mut required, data.item(), ty),
        _ => {}
    }
    required
}

/// Each `T: 'a` of a struct or an enum, at the arguments that `ty` gives it.
fn add_required<'a>(
    implied: &mut Vec<(TypeRef<'a>, Lifetime)>,
    data: ItemRef<'a>,
    ty: TypeRef<'a>,
) {
    let mut arguments = Vec::new();
    push_children(&mut arguments, ty);
    for (longer, shorter) in data.outliving_types() {
        if let (Head::Parameter(index), Lifetime::Declared(position)) = (longer.head(), shorter)
            && let Some(argument) = arguments.get(index as usize)
            && let Some(lifetime) = ty.lifetimes().get(position as usize)
        {
            implied.push((*argument, *lifetime));
        }
    }
}

fn push_children<'a>(types: &mut Vec<TypeRef<'a>>, ty: TypeRef<'a>) {
    for child in ty.children() {
        types.push(child);
    }
}

fn is_among(lifetime: Lifetime, declared: &[u32]) -> bool {
    matches!(lifetime, Lifetime::Declared(index) if declared.contains(&index))
}
