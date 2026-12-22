// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Inferring the impls that types hold, and refusing code that would pass over a named impl.

ghost {
  from Rattle.typeck.specs.Ids use
    Grows, HasAnyTy, HasExpr, HasGoal, HasItem, HasKind, HasTy, HasTys, Ids, NamesTrait
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::checker::operators::trait_for;
use crate::checker::{Checker, is_named};
use crate::context::Context;
use crate::{Callee, Error, Expr, ExprKind, PatternKind, UnaryOp};
use base::{ItemId, SmallVec, Span};
use crate::sleepers::Role;
use resolve::Method;
use syntax::{GenericArgument, List, Segment};
use traits::Mixing;
use types::{Goal, Head, Item, ItemKind, LangItem, Origin, Owner, Parameter, Scalar, Ty};

impl<'src> Checker<'src> {
    /// Leaves a type's undecided witnesses to the rest of the body, as after `let set = Set::new()`.
    /// No code can write a returned type, so one of its witnesses doesn't hold up a trait's arguments.
    #[inline(never)]
    pub(crate) fn postpone_witnesses(&mut self, item: &Item, ty: Ty)
        requires { HasItem self.old.cx item.now × HasTy self.old.cx ty }
        ensures { self.new.cx ≡ self.old.cx }
    {
        let arguments = SmallVec::from_slice(self.cx.children(ty));
        let parameters = item.generics().parameters();
        if arguments.len() != parameters.len() {
            return self.cx.note_flaw();
        }

        for index in 0..parameters.len() {
            let witness = arguments.as_slice()[index];
            if self.cx.unknown_kind(witness).is_some()
                && let &Parameter::Witness(bound) = &parameters[index]
                && let Head::Bound { trait_id, .. } = item.table().head_at(bound)
                && self.cx.scope().only_chooses_code(trait_id)
                && (item.table().children_at(bound).len() < 2 || !is_returned(item))
                && !self.is_postponed(witness)
            {
                self.cx.postpone(witness);
            }
        }
    }

    #[inline]
    pub(crate) fn has_to_wait(&self, goal: Goal) -> bool
        requires { HasGoal self.now.cx goal }
    {
        !self.cx.postponed().is_empty()
            && matches!(goal, Goal::Holds { witness, .. } if self.is_postponed(witness))
    }

    /// Stops waiting if an associated type is needed now, since a postponed witness may decide it.
    #[inline(never)]
    pub(crate) fn resume_for(&mut self, needed: Ty)
        requires { HasTy self.old.cx needed }
        ensures { Grows self.old.cx self.new.cx }
    {
        if self.cx.unknown_kind(needed).is_some() && self.is_pending_part(needed) {
            self.resume();
        }
    }

    /// The same, for a trait's argument.
    #[inline(never)]
    pub(crate) fn resume_for_argument(&mut self, needed: Ty)
        requires { HasTy self.old.cx needed }
        ensures { Grows self.old.cx self.new.cx }
    {
        if self.is_postponed_argument(needed) {
            self.resume();
        }
    }

    fn resume(&mut self)
        ensures { Grows self.old.cx self.new.cx }
    {
        self.cx.clear_postponed();
        self.wake_goals();
        self.solve();
    }

    fn is_pending_part(&self, needed: Ty) -> bool
        requires { HasTy self.now.cx needed }
    {
        if matches!(self.cx.head(needed), Head::Unknown(it) if self.stuck_goals.is_sought(it)) {
            return true;
        }
        for &(_, goal) in self.recent_goals() {
            if matches!(goal, Goal::Part { ty, .. } if self.cx.resolve(ty) == self.cx.resolve(needed))
            {
                return true;
            }
        }
        false
    }

    fn is_postponed_argument(&self, needed: Ty) -> bool
        requires { HasTy self.now.cx needed }
    {
        let Head::Unknown(unknown) = self.cx.head(needed) else {
            return false;
        };
        let role = Role::of(self.cx.unknown_kind(needed));
        for &id in self.stuck_goals.waiting_as(unknown, role).as_slice() {
            if let Some(&(_, goal)) = self.cx.pending().get(id)
                && self.postpones_argument(goal, needed)
            {
                return true;
            }
        }
        for &(_, goal) in self.recent_goals() {
            if self.postpones_argument(goal, needed) {
                return true;
            }
        }
        false
    }

    fn postpones_argument(&self, goal: Goal, needed: Ty) -> bool
        requires { HasGoal self.now.cx goal × HasTy self.now.cx needed }
    {
        if let Goal::Holds { bound, witness } = goal
            && let Some(arguments) = self.cx.children(bound).get(1..)
        {
            return self.is_among(needed, arguments) && self.is_postponed(witness);
        }
        false
    }

    fn is_among(&self, needed: Ty, types: &[Ty]) -> bool
        requires { HasTy self.now.cx needed × HasTys self.now.cx types.now }
    {
        for &ty in types {
            if self.cx.resolve(ty) == self.cx.resolve(needed) {
                return true;
            }
        }
        false
    }

    fn is_postponed(&self, witness: Ty) -> bool
        requires { HasTy self.now.cx witness }
    {
        if self.cx.unknown_kind(witness).is_none() {
            return false;
        }
        let unknown = self.cx.resolve(witness);
        for &other in self.cx.postponed() {
            if self.cx.resolve(other) == unknown {
                return true;
            }
        }
        false
    }

    pub(crate) fn has_impl_name(&mut self, written: List<'src, GenericArgument<'src>>) -> bool
        ensures { self.new.cx ≡ self.old.cx }
    {
        for index in 0..written.len() {
            if let GenericArgument::Type(ty) = written.element(index)
                && self.cx.is_impl_name(ty)
            {
                return true;
            }
        }
        false
    }

    /// `method::<Name>`, which gives witnesses as well as types.
    #[inline(never)]
    pub(crate) fn named_arguments(
        &mut self,
        method: &Item,
        segment: Segment<'src>,
        types: &[Ty],
    ) -> Option<Ty>
        requires { HasItem self.old.cx method.now × HasTys self.old.cx types.now }
        ensures { Grows self.old.cx self.new.cx × HasAnyTy self.new.cx result }
    {
        let Some(inherited) = types.get(..method.generics().inherited() as usize) else {
            self.cx.note_flaw();
            return None;
        };
        match self.cx.resolve_method_arguments(method, inherited, segment) {
            Ok(arguments) => {
                let span = self.at(segment.name().span());
                self.cx.defer(span);
                if arguments.len() != types.len() {
                    self.cx.note_flaw();
                    return None;
                }
                for (&ty, &given) in types.iter().zip(arguments.as_slice()) {
                    self.expect(span, given, ty);
                }
                self.cx.method_as_written(method, arguments.as_slice(), &[])
            }
            Err((span, error)) => {
                self.cx.drop_new_goals();
                self.report(self.at(span), Error::Unresolved(error));
                None
            }
        }
    }

    /// In a named impl, `self.cmp(other)` is as likely to mean the default as the impl itself.
    pub(crate) fn is_ambiguous_self_call(
        &self,
        receiver: syntax::Expr<'src>,
        method: Method,
    ) -> bool {
        matches!(method.signature.owner().enclosing_trait(), Some(id) if self.cx.scope().is_in_name_of(id))
            && is_self(receiver)
    }

    /// The first goal that is stuck because two imports fit it.
    pub(crate) fn first_ambiguous(&self) -> Option<Span> {
        for &(span, goal) in self.cx.pending() {
            if matches!(goal, Goal::Holds { bound, .. } if self.cx.imports_fitting(bound) > 1) {
                return Some(span);
            }
        }
        None
    }

    /// This comes once every type is known.
    #[inline(never)]
    pub(crate) fn check_named_impls(&mut self)
        ensures { Grows self.old.cx self.new.cx }
    {
        for index in 0..self.cx.len() {
            let expr = self.cx.nth(index);
            if let Some(mixing) = self.mixing_in(expr) {
                self.report(self.cx.span(expr), Error::Mixed(mixing));
            } else if self.hides_imported_order(expr) {
                self.report(self.cx.span(expr), Error::BuiltInOperator);
            } else {
                self.check_searches_after(expr);
            }
        }
        if let Some(span) = self.cx.hidden_span() {
            self.check_real_witnesses(span);
        }

        let mut position = 0;
        while let Some(&expr) = self.cx.operators().get(position) {
            if self.bypasses_import(expr) {
                self.report(self.cx.span(expr), Error::BuiltInOperator);
            }
            position += 1;
        }

        for index in 0..self.cx.all_patterns().len() {
            if let Some(&(PatternKind::Equal(_), ty, span)) = self.cx.all_patterns().get(index)
                && !matches!(self.cx.head(ty), Head::Scalar(_))
                && self.has_either_import(LangItem::PartialEq, &[ty])
            {
                self.report(span, Error::BuiltInOperator);
            }
        }
    }

    fn check_real_witnesses(&mut self, span: Span)
        ensures { Grows self.old.cx self.new.cx }
    {
        let mut witnesses = SmallVec::new();
        for &(_, witness) in self.cx.real_witnesses() {
            witnesses.push(witness);
        }
        self.check_parts_kept(span, witnesses.as_slice());
    }

    /// A `dyn` searches for each supertrait, and whoever calls `into_iter` searches for `Iterator`.
    fn check_searches_after(&mut self, expr: Expr)
        requires { HasExpr self.old.cx expr }
        ensures { Grows self.old.cx self.new.cx }
    {
        let types = match self.cx.kind(expr) {
            ExprKind::Table(types) => types,
            ExprKind::Call(Callee::Item(id, types), _) if is_into_iter(&self.cx, id) => types,
            _ => return,
        };
        let witnesses = SmallVec::from_slice(self.cx.types(types));
        self.check_parts_kept(self.cx.span(expr), witnesses.as_slice());
    }

    fn check_parts_kept(&mut self, span: Span, witnesses: &[Ty])
        requires { HasTys self.old.cx witnesses.now }
        ensures { Grows self.old.cx self.new.cx }
    {
        for &witness in witnesses {
            if let Some(mixing) = self.cx.replaced_part(witness) {
                return self.report(span, Error::Mixed(mixing));
            }
        }
    }

    /// An integer's own `min`, `max` and `clamp` hide `Ord`'s, and use the default order.
    fn hides_imported_order(&mut self, expr: Expr) -> bool
        requires { HasExpr self.old.cx expr }
        ensures { Grows self.old.cx self.new.cx }
    {
        if let ExprKind::Call(Callee::Item(id, _), _) | ExprKind::Function(id, _) = self
            .cx
            .kind(expr)
            && let Some(scalar) = integer_ordered_by(&self.cx, id)
        {
            let ty = self.cx.leaf(Head::Scalar(scalar));
            return self.has_import(LangItem::Ord, &[ty])
                || self.has_import(LangItem::LooseOrd, &[ty]);
        }
        false
    }

    fn mixing_in(&mut self, expr: Expr) -> Option<Mixing>
        requires { HasExpr self.old.cx expr }
        ensures { Grows self.old.cx self.new.cx }
    {
        match self.cx.kind(expr) {
            ExprKind::Call(Callee::Item(id, types) | Callee::Dyn(id, types), _)
            | ExprKind::Function(id, types)
            | ExprKind::Const(id, types) => {
                let arguments = SmallVec::from_slice(self.cx.types(types));
                self.cx.find_mixing(id, arguments.as_slice())
            }
            ExprKind::Table(types) => {
                let witnesses = SmallVec::from_slice(self.cx.types(types));
                self.cx.mixing_within(witnesses.as_slice())
            }
            _ => None,
        }
    }

    /// An operator on scalars calls no impl.
    fn bypasses_import(&mut self, operator: Expr) -> bool
        requires { HasExpr self.old.cx operator }
        ensures { Grows self.old.cx self.new.cx }
    {
        let Some((lang, operands)) = trait_behind(self.cx.kind(operator)) else {
            return false;
        };

        let (mut scalars, mut written) = (SmallVec::new(), SmallVec::new());
        for &operand in operands.as_slice() {
            scalars.push(self.cx.ty(operand));
            // The operator may have read through a reference.
            written.push(match self.cx.kind(operand) {
                ExprKind::Deref(reference) => self.cx.ty(reference),
                _ => self.cx.ty(operand),
            });
        }
        if let (&[left, right], &[first, second]) = (scalars.as_slice(), written.as_slice())
            && (self.has_import(lang, &[left, second]) || self.has_import(lang, &[first, right]))
        {
            return true;
        }
        self.has_either_import(lang, scalars.as_slice())
            || self.has_either_import(lang, written.as_slice())
    }

    /// Of the trait, or of its loose version.
    fn has_either_import(&mut self, lang: LangItem, arguments: &[Ty]) -> bool
        requires { HasTys self.old.cx arguments.now × NamesTrait lang }
        ensures { Grows self.old.cx self.new.cx }
    {
        if self.has_import(lang, arguments) {
            return true;
        }
        let Some(&ty) = arguments.first() else {
            return false;
        };
        match lang {
            LangItem::PartialEq => self.has_import(LangItem::LoosePartialEq, &[ty, ty]),
            LangItem::PartialOrd => self.has_import(LangItem::LoosePartialOrd, &[ty, ty]),
            _ => false,
        }
    }

    /// Whether a bound in scope gives the type this trait, so that a caller may give it a name.
    pub(crate) fn has_bound(&mut self, lang: LangItem, ty: Ty) -> bool
        requires { HasTy self.old.cx ty × NamesTrait lang }
        ensures { Grows self.old.cx self.new.cx }
    {
        if matches!(self.cx.head(ty), Head::Parameter(_) | Head::Part(_))
            && let Some(trait_id) = self.cx.lang(lang)
            && let Some(witness) = self.cx.witness(trait_id, ty)
        {
            return !matches!(self.cx.head(witness), Head::Impl(_));
        }
        false
    }

    /// Whether an import fits this trait, given `Self` and its other arguments.
    pub(crate) fn has_import(&mut self, lang: LangItem, arguments: &[Ty]) -> bool
        requires { HasTys self.old.cx arguments.now × NamesTrait lang }
        ensures { Grows self.old.cx self.new.cx }
    {
        if self.cx.has_imports()
            && let Some(trait_id) = self.cx.lang(lang)
        {
            let bound = self.cx.bound(trait_id, true, arguments);
            return self.cx.imports_fitting(bound) > 0;
        }
        false
    }

    /// Whether one of these types holds a witness that a `dyn` hides.
    pub(crate) fn holds_hidden_witness(&self, types: &[Ty]) -> bool
        requires { HasTys self.now.cx types.now }
    {
        self.cx.any_part(types, |part| {
            matches!(self.cx.head(part), Head::Part(_)) && self.cx.is_from_dyn(part)
        })
    }

    #[inline]
    pub(crate) fn is_overridden(&self, lang: LangItem, ty: Ty) -> bool
        requires { HasTy self.now.cx ty }
    {
        self.cx.has_imports()
            && matches!(self.cx.lang(lang), Some(id) if self.cx.is_overridden(id, ty))
    }
}

/// Whether it is a future or an `impl Trait`.
fn is_returned(item: &Item) -> bool {
    matches!(item.kind(), ItemKind::Type(it) if matches!(it.origin(), Origin::Coroutine(_) | Origin::Opaque(_)))
}

fn integer_ordered_by(cx: &Context, function: ItemId) -> Option<Scalar> {
    let item = cx.items().find(function)?;
    if matches!(item.name(), "min" | "max" | "clamp")
        && let ItemKind::Function(it) = item.kind()
        && let Owner::Impl(id) = it.owner()
        && let Some(owner) = cx.items().find(id)
        && let ItemKind::Impl(block) = owner.kind()
        && block.implements().is_none()
        && let Head::Scalar(scalar @ Scalar::Int(_)) = owner.own_table().head_at(block.self_ty())
    {
        return Some(scalar);
    }
    None
}

fn is_into_iter(cx: &Context, function: ItemId) -> bool {
    matches!(cx.lang(LangItem::IntoIterator), Some(id) if id.child("into_iter") == function)
}

/// The trait that a built-in operator stands for, and the operands whose types are its arguments.
fn trait_behind(operator: ExprKind) -> Option<(LangItem, SmallVec<Expr>)>
    ensures lang { IfSome result (λ it. NamesTrait it.0) }
    ensures operands {
        (ids : Ids) → HasKind ids operator → IfSome result (λ it. All (HasExpr ids) it.1)
    }
{
    Some(match operator {
        ExprKind::Unary(UnaryOp::Neg, operand) => (LangItem::Neg, SmallVec::from_slice(&[operand])),
        ExprKind::Unary(UnaryOp::Not, operand) => (LangItem::Not, SmallVec::from_slice(&[operand])),
        ExprKind::Binary(op, left, right) => match op.traits() {
            Some((arithmetic, _)) => (arithmetic, SmallVec::from_slice(&[left, right])),
            None => (trait_for(op), SmallVec::from_slice(&[left])),
        },
        ExprKind::Assign(Some(op), left, right) => (
            op.traits()?.1,
            SmallVec::from_slice(&[left, right]),
        ),
        _ => return None,
    })
}

/// `self`, perhaps borrowed or dereferenced.
fn is_self(source: syntax::Expr<'_>) -> bool {
    let mut inner = source;
    while let syntax::ExprKind::Deref(place) | syntax::ExprKind::Borrow { place, .. } = inner.kind()
    {
        inner = place;
    }
    matches!(inner.kind(), syntax::ExprKind::Path(path) if is_named(path, "self"))
}
