// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Indexing, and unsized places: `*vec` and `base[start..end]`.
//!
//! No type is unsized, so such a place has the type of the most that it can lend. It can only be
//! borrowed, indexed or compared, or be a receiver.

ghost { from Rattle.typeck.specs.Forms use Continues, HasRest };
ghost {
  from Rattle.typeck.specs.Ids use
    Builds, Grows, HasAnyTy, HasExpr, HasOperand, HasTrait, HasTy, HasTys, Makes, NamesTrait
};
ghost { from RattleLemmas.Options use IfSome };

use super::Checker;
use super::coercions::lent_as;
use super::derefs::Derefs;
use super::steps::{Part, Rest, Step, done};
use crate::{Error, Expr, ExprKind};
use base::{ItemId, Span};
use traits::Implements;
use types::{Access, Head, IntTy, LangItem, Lifetime, Scalar, Ty};

type Source<'src> = syntax::Expr<'src>;

#[derive(Clone, Copy)]
pub(super) struct Operand {
    pub(super) expr: Expr,
    pub(super) is_unsized: bool,
}

impl Operand {
    #[inline]
    pub(super) fn sized(expr: Expr) -> Self
        ensures { result.expr ≡ expr }
    {
        Operand {
            expr,
            is_unsized: false,
        }
    }

    pub(super) fn not_sized(expr: Expr) -> Self
        ensures { result.expr ≡ expr }
    {
        Operand {
            expr,
            is_unsized: true,
        }
    }
}

/// Which unsized places the context of `*pointer` or `base[index]` can use.
#[derive(Clone, Copy)]
pub(super) enum Unsized {
    Any,
    Slices,
    None,
}

impl<'src> Checker<'src> {
    /// Like `expr`, where an unsized place is allowed.
    #[inline(always)]
    pub(super) fn maybe_unsized(
        &mut self,
        source: Source<'src>,
        expected: Option<Ty>,
        allowed: Unsized,
        rest: Rest<'src>,
    ) -> Step
        requires { HasAnyTy self.old.cx expected × HasRest self.old.cx rest }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let span = self.at(source.span());
        match source.kind() {
            syntax::ExprKind::Deref(pointer) => self.then(
                Part::Deref(span, allowed, pointer),
                None,
                rest,
            ),
            syntax::ExprKind::Index { operand, index } => self.then(
                Part::Index(span, allowed, operand, index),
                None,
                rest,
            ),
            _ => self.expr(source, expected, rest),
        }
    }

    /// What patterns will be matched against, which may be unsized, like `*slice` or `list[..]`.
    #[inline(always)]
    pub(super) fn scrutinee(&mut self, source: Source<'src>, rest: Rest<'src>) -> Step
        requires { HasRest self.old.cx rest }
        ensures { Continues self.old.cx self.new.cx result }
    {
        self.maybe_unsized(source, None, Unsized::Slices, rest)
    }

    pub(super) fn if_allowed(&mut self, span: Span, allowed: Unsized, place: Operand) -> Step
        requires { HasOperand self.old.cx place }
        ensures { Continues self.old.cx self.new.cx result }
    {
        if !place.is_unsized {
            return done(place.expr);
        }
        let is_allowed = match allowed {
            Unsized::Any => true,
            Unsized::Slices => self.slice_of(self.cx.ty(place.expr)).is_some(),
            Unsized::None => false,
        };
        if is_allowed {
            Step::DoneUnsized(place.expr)
        } else {
            done(self.reject(span, Error::UnborrowedSlice))
        }
    }

    /// `&place` or `&mut place`, for an unsized one.
    pub(super) fn lend(&mut self, span: Span, place: Expr, access: Access) -> Option<Expr>
        requires { HasExpr self.old.cx place }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasExpr self.new.cx) }
    {
        let lent = self.lend_tentatively(span, place, access)?;
        if access == Access::Shared {
            self.share_array_under(place);
        }
        Some(lent)
    }

    /// The same, but the place can still be lent in another way.
    pub(super) fn lend_tentatively(
        &mut self,
        span: Span,
        place: Expr,
        access: Access,
    ) -> Option<Expr>
        requires { HasExpr self.old.cx place }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasExpr self.new.cx) }
    {
        let ty = self.cx.ty(place);
        if !matches!(self.lang_of(ty), None | Some(LangItem::RefStr)) {
            let (owner, target) = self.cx.as_wide(ty)?;
            let lent = self.wide_type(lent_as(owner, access)?, target)?;
            return Some(self.cx.add(ExprKind::Reborrow(place), lent, span));
        }

        let kind = match self.cx.kind(place) {
            _ if access != Access::Shared => return None,
            ExprKind::Elements(_) | ExprKind::Subslice(..) => ExprKind::Reborrow(place),
            _ => ExprKind::Value(place),
        };
        Some(self.cx.add(kind, ty, span))
    }

    /// Borrows a temporary array at once, so that `&[1, 2][..]` can be promoted.
    pub(super) fn share_array_under(&mut self, place: Expr)
        requires { HasExpr self.old.cx place }
        ensures { Grows self.old.cx self.new.cx }
    {
        let mut elements = place;
        while let ExprKind::Subslice(whole, _) = self.cx.kind(elements) {
            elements = whole;
        }
        if let ExprKind::Elements(array) = self.cx.kind(elements)
            && !self.cx.kind(array).is_place()
            && self.cx.head(self.cx.ty(array)) == Head::Array
        {
            let reference = self.borrow(Access::Shared, array);
            let pointee = self.pointee(reference, self.cx.ty(array));
            self.cx.set_kind(elements, ExprKind::Elements(pointee));
        }
    }

    /// Whether a type is known to dereference to a slice or to text.
    pub(super) fn has_contents(&self, ty: Ty) -> bool
        requires { HasTy self.now.cx ty }
    {
        self.cx.unknown_kind(ty).is_none()
            && (self.candidate(LangItem::DerefSlice, ty).is_some()
                || self.candidate(LangItem::DerefStr, ty).is_some())
    }

    /// `*owner`, if that is a slice or text.
    pub(super) fn contents(&mut self, owner: Expr) -> Option<Expr>
        requires { HasExpr self.old.cx owner }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasExpr self.new.cx) }
    {
        let (ty, span) = (self.cx.ty(owner), self.cx.span(owner));
        if !matches!(
            self.head(ty),
            Head::Named(_) | Head::Parameter(_) | Head::Part(_)
        ) {
            return None;
        }
        if matches!(
            self.lang_of(ty),
            Some(LangItem::RefSlice | LangItem::MutSlice | LangItem::RefStr)
        ) {
            return Some(owner);
        }
        if let Some(elements) = self.pinned_elements(owner) {
            return Some(elements);
        }

        let lent = if let Some(trait_id) = self.deref_trait(span, LangItem::DerefSlice, ty) {
            let kind = match self.candidate(LangItem::DerefSliceMut, ty) {
                Some(_) => LangItem::MutSlice,
                None => LangItem::RefSlice,
            };
            let element = self.require_output(span, trait_id, &[ty]);
            self.wide_type(kind, element)?
        } else {
            let trait_id = self.deref_trait(span, LangItem::DerefStr, ty)?;
            self.require_trait(span, trait_id, &[ty]);
            let text = Head::Named(self.cx.lang(LangItem::RefStr)?);
            self.cx.make(text, &[Lifetime::Inferred], &[])
        };
        Some(self.cx.add(ExprKind::Elements(owner), lent, span))
    }

    /// `*owner`, if that is a slice, text or what `DerefUnsized` lends.
    pub(super) fn unsized_target(&mut self, owner: Expr) -> Option<Expr>
        requires { HasExpr self.old.cx owner }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasExpr self.new.cx) }
    {
        if let Some(contents) = self.contents(owner) {
            return Some(contents);
        }
        let (ty, span) = (self.cx.ty(owner), self.cx.span(owner));
        if !matches!(
            self.cx.head(ty),
            Head::Named(_) | Head::Parameter(_) | Head::Part(_)
        ) {
            return None;
        }

        let trait_id = self.deref_trait(span, LangItem::DerefUnsized, ty)?;
        let lent = self.require_output(span, trait_id, &[ty]);

        // Elaboration tells the trait by the kind of reference.
        if !matches!(self.head(lent), Head::Named(_))
            || !matches!(self.lang_of(lent), None | Some(LangItem::RefDyn))
        {
            return None;
        }
        let most = match (
            self.cx.as_wide(lent),
            self.candidate(LangItem::DerefUnsizedMut, ty),
        ) {
            (Some((_, object)), Some(_)) => self.wide_type(LangItem::MutDyn, object)?,
            _ => lent,
        };
        Some(self.cx.add(ExprKind::Elements(owner), most, span))
    }

    /// One of the traits behind `*`, if the type may have it. Its arguments can decide which.
    pub(super) fn deref_trait(&mut self, span: Span, lang: LangItem, ty: Ty) -> Option<ItemId>
        requires { HasTy self.old.cx ty × NamesTrait lang }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasTrait self.new.cx) }
    {
        let trait_id = self.candidate(lang, ty)?;
        let holds = self.holds_beside(span, trait_id, LangItem::Deref, ty)
            && self.holds_beside(span, trait_id, LangItem::DerefSlice, ty)
            && self.holds_beside(span, trait_id, LangItem::DerefStr, ty)
            && self.holds_beside(span, trait_id, LangItem::DerefUnsized, ty);
        if holds { Some(trait_id) } else { None }
    }

    /// If its head has both traits, whether the type may have the first. Its unknowns mustn't leave
    /// both possible.
    fn holds_beside(&mut self, span: Span, trait_id: ItemId, other: LangItem, ty: Ty) -> bool
        requires { HasTrait self.old.cx trait_id × NamesTrait other × HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx }
    {
        if self.cx.lang(other) == Some(trait_id) {
            return true;
        }
        let Some(rival) = self.candidate(other, ty) else {
            return true;
        };

        self.solve();
        if matches!(self.cx.probe(trait_id, ty), Implements::No) {
            return false;
        }
        if self.cx.has_unknown(ty) && !matches!(self.cx.probe(rival, ty), Implements::No) {
            self.report(span, Error::AnnotationNeeded);
        }
        true
    }

    pub(super) fn index(
        &mut self,
        span: Span,
        allowed: Unsized,
        base: Source<'src>,
        index: Source<'src>,
    ) -> Step
        ensures { Continues self.old.cx self.new.cx result }
    {
        let rest = Rest::IndexBase(span, allowed, index);
        self.maybe_unsized(base, None, Unsized::Any, rest)
    }

    pub(super) fn element(&mut self, span: Span, written: Expr, index: Expr) -> Operand
        requires { HasExpr self.old.cx written × HasExpr self.old.cx index }
        ensures { Grows self.old.cx self.new.cx × HasOperand self.new.cx result }
    {
        let mut base = written;
        let mut derefs = Derefs::new();
        loop {
            if let Some(found) = self.index_at(span, base, index) {
                return found;
            }
            let Some(next) = self.next_deref(&mut derefs, base) else {
                break;
            };
            base = next;
        }

        let ty = self.cx.ty(base);
        Operand::sized(self.reject_type(span, ty, Error::CannotIndex(ty)))
    }

    /// Whether a type's `Index` for numbers and ranges is known to be that of its slice.
    fn indexes_as_its_slice(&self, ty: Ty) -> bool
        requires { HasTy self.now.cx ty }
    {
        match self.cx.head(ty) {
            Head::Named(id) => self.cx.item(id).is_in_library(),
            head => head == Head::Array,
        }
    }

    /// A type's own `Index` comes first. But the library's lists take numbers and ranges as their
    /// slices do, which gives the same element and has a contract.
    fn index_at(&mut self, span: Span, base: Expr, index: Expr) -> Option<Operand>
        requires { HasExpr self.old.cx base × HasExpr self.old.cx index }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasOperand self.new.cx) }
    {
        let (ty, index_ty) = (self.cx.ty(base), self.cx.ty(index));
        let is_array = self.head(ty) == Head::Array;
        let elements = if is_array {
            Some(base)
        } else if !self.indexes_as_its_slice(ty) && self.candidate(LangItem::Index, ty).is_some() {
            // Its contents aren't used, so their impl needn't hold, and decides no type.
            self.solve();

            None
        } else {
            self.contents(base)
        };

        if self.cx.unknown_kind(ty).is_none()
            && let Some(trait_id) = self.candidate(LangItem::Index, ty)
            && (elements.is_none() || self.candidate(LangItem::Subslice, index_ty).is_none())
        {
            return Some(Operand::sized(self.overloaded_index(span, trait_id, base, index)));
        }

        let mut whole = elements?;
        let whole_ty = self.cx.ty(whole);
        if !matches!(self.head(index_ty), Head::Named(_) | Head::Tuple)
            && let Some(element) = self.element_of(whole_ty)
        {
            let word = self.scalar(Scalar::Int(IntTy::Usize));
            let position = self.coerce(index, word);
            return Some(Operand::sized(
                self.cx.add(ExprKind::Index(whole, position), element, span),
            ));
        }

        if let Some((element, _)) = self.cx.as_array(ty) {
            let slice = self.wide_type(LangItem::MutSlice, element)?;
            whole = self
                .cx
                .add(ExprKind::Elements(base), slice, self.cx.span(base));
        }
        Some(Operand::not_sized(self.subslice(span, whole, index)?))
    }

    /// Of an array or a slice. Text has none.
    fn element_of(&self, ty: Ty) -> Option<Ty>
        requires { HasTy self.now.cx ty }
        ensures { IfSome result (HasTy self.now.cx) }
    {
        match self.cx.as_array(ty) {
            Some((element, _)) => Some(element),
            None => Some(self.cx.as_slice(ty)?.1),
        }
    }

    fn overloaded_index(&mut self, span: Span, trait_id: ItemId, base: Expr, written: Expr) -> Expr
        requires {
            HasTrait self.old.cx trait_id × HasExpr self.old.cx base × HasExpr self.old.cx written
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let ty = self.cx.ty(base);
        let wanted = self.deduced_operand(trait_id, ty);
        if self.cx.unknown_kind(wanted).is_some() && self.is_library_type(ty) {
            return self.index_by_query(span, trait_id, base, written, wanted);
        }
        let index = self.coerce(written, wanted);
        let output = self.require_output(span, trait_id, &[ty, self.cx.ty(index)]);
        self.cx
            .add(ExprKind::OverloadedIndex(base, index), output, span)
    }

    /// A map's impl is known before its index, which that impl may coerce.
    fn index_by_query(
        &mut self,
        span: Span,
        trait_id: ItemId,
        base: Expr,
        written: Expr,
        wanted: Ty,
    ) -> Expr
        requires {
            HasTrait self.old.cx trait_id
            × HasExpr self.old.cx base
            × HasExpr self.old.cx written
            × HasTy self.old.cx wanted
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let witness = self.require_trait(span, trait_id, &[self.cx.ty(base), wanted]);
        self.solve();
        let query = self.index_as_query(witness, written, wanted);
        let index = self.coerce(query, wanted);
        let output = self.output_of(span, trait_id, witness);
        self.solve();
        self.cx
            .add(ExprKind::OverloadedIndex(base, index), output, span)
    }

    /// The range has to cut each kind of slice that `whole` can lend.
    fn subslice(&mut self, span: Span, whole: Expr, range: Expr) -> Option<Expr>
        requires { HasExpr self.old.cx whole × HasExpr self.old.cx range }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasExpr self.new.cx) }
    {
        let (ty, trait_id) = (self.cx.ty(whole), self.cx.lang(LangItem::Subslice)?);
        self.require_cut(span, trait_id, range, ty);
        if let Some((Access::Unique, element)) = self.cx.as_slice(ty)
            && !self.cx.has_reported()
        {
            let shared = self.wide_type(LangItem::RefSlice, element)?;
            self.require_cut(span, trait_id, range, shared);
        }
        Some(self.cx.add(ExprKind::Subslice(whole, range), ty, span))
    }

    fn require_cut(&mut self, span: Span, trait_id: ItemId, range: Expr, slice: Ty)
        requires {
            HasTrait self.old.cx trait_id × HasExpr self.old.cx range × HasTy self.old.cx slice
        }
        ensures { Grows self.old.cx self.new.cx }
    {
        let output = self.require_output(span, trait_id, &[self.cx.ty(range), slice]);
        self.expect(span, output, slice);
    }

    /// Requires a trait, and gives its associated type.
    pub(super) fn require_output(&mut self, span: Span, trait_id: ItemId, arguments: &[Ty]) -> Ty
        requires { HasTrait self.old.cx trait_id × HasTys self.old.cx arguments.now }
        ensures { Makes self.old.cx self.new.cx result }
    {
        let witness = self.require_trait(span, trait_id, arguments);
        let output = self.output_of(span, trait_id, witness);
        self.solve();
        output
    }
}
