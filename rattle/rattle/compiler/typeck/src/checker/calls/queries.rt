// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the dialect's maps and sets look a key up by.
//!
//! A query is a reference to something that the key borrows as. That may be text or a slice, so its
//! parameter can't be declared as a `&Q`. This gives it the coercions that such a parameter has.

ghost {
  from Rattle.typeck.specs.Ids use
    Builds, Grows, HasAnyTy, HasCallee, HasExpr, HasItem, HasTy, HasTys
};
ghost { from Rattle.types.specs.Table use Has };

use crate::checker::Checker;
use crate::{Callee, Expr};
use types::{Access, Head, Item, LangItem, Parameter, Table, Ty, UnknownKind};

impl Checker<'_> {
    /// The argument for a parameter of type `ty`, which is still to be coerced to that.
    #[inline]
    pub(super) fn argument_as_query(&mut self, callee: Callee, value: Expr, ty: Ty) -> Expr
        requires { HasCallee self.old.cx callee × HasExpr self.old.cx value × HasTy self.old.cx ty }
        ensures { Builds self.old.cx self.new.cx result }
    {
        if self.cx.unknown_kind(ty) == Some(UnknownKind::Any)
            && let Callee::Item(id, types) = callee
            && let Some(key) = self.key_at(self.cx.item(id), self.cx.types(types), ty)
        {
            return self.as_query(key, value, ty);
        }
        value
    }

    /// Lets the parts of a borrowed query be coerced, as those of a tuple. Any other may be of a type that
    /// has its own impl.
    pub(super) fn foresee_query(&mut self, callee: Callee, source: syntax::Expr<'_>, ty: Ty)
        requires { HasCallee self.old.cx callee × HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx }
    {
        if self.cx.unknown_kind(ty) == Some(UnknownKind::Any)
            && matches!(source.kind(), syntax::ExprKind::Borrow { .. })
            && let Callee::Item(id, types) = callee
            && let Some(key) = self.key_at(self.cx.item(id), self.cx.types(types), ty)
        {
            self.deduce_query(key, ty);
        }
    }

    /// The same for an index, given the witness of `Index`.
    pub(crate) fn index_as_query(&mut self, witness: Ty, value: Expr, ty: Ty) -> Expr
        requires { HasTy self.old.cx witness × HasExpr self.old.cx value × HasTy self.old.cx ty }
        ensures { Builds self.old.cx self.new.cx result }
    {
        if let Head::Impl(id) = self.cx.head(witness)
            && let Some(key) = self.key_at(self.cx.item(id), self.cx.children(witness), ty)
        {
            return self.as_query(key, value, ty);
        }
        value
    }

    fn as_query(&mut self, key: Ty, value: Expr, query: Ty) -> Expr
        requires { HasTy self.old.cx key × HasExpr self.old.cx value × HasTy self.old.cx query }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let ty = self.cx.ty(value);
        let Some((access, pointee)) = self.as_reference(ty) else {
            let shared = self.as_shared(ty);
            return self.coerce(value, shared);
        };
        if self.deduce_query(key, query) || access != Access::Unique {
            return value;
        }
        let shared = self.cx.reference(Access::Shared, pointee);
        self.coerce(value, shared)
    }

    /// The type of the key, if `ty` is the argument of a parameter that the item bounds as a query.
    fn key_at(&self, item: &Item, arguments: &[Ty], ty: Ty) -> Option<Ty>
        requires {
            HasItem self.now.cx item.now × HasTys self.now.cx arguments.now × HasTy self.now.cx ty
        }
        ensures { HasAnyTy self.now.cx result }
    {
        let (query, key) = self.query_and_key(item)?;
        let (&found, &key_ty) = (arguments.get(query as usize)?, arguments.get(key as usize)?);
        if self.cx.head(found) == self.cx.head(ty) {
            Some(key_ty)
        } else {
            None
        }
    }

    /// The positions of `Q` and `K`, in an item's bound such as `Q: LooseEquivalent<K>`.
    fn query_and_key(&self, item: &Item) -> Option<(u32, u32)>
        requires { HasItem self.now.cx item.now }
    {
        let parameters = item.generics().parameters();
        for index in 0..parameters.len() {
            if let &Parameter::Witness(bound) = &parameters[index]
                && let Head::Bound { trait_id, .. } = item.table().head_at(bound)
                && (self.cx.lang(LangItem::LooseEquivalent) == Some(trait_id)
                    || self.cx.lang(LangItem::LooseComparable) == Some(trait_id))
            {
                return two_parameters(item.table(), bound);
            }
        }
        None
    }

    /// Makes the query a `&K`, if the key can be borrowed only as itself.
    fn deduce_query(&mut self, key: Ty, query: Ty) -> bool
        requires { HasTy self.old.cx key × HasTy self.old.cx query }
        ensures { Grows self.old.cx self.new.cx }
    {
        let Some(trait_id) = self.cx.lang(LangItem::LooseBorrow) else {
            return false;
        };
        self.head(key);
        if self.may_be_borrowed_as_target(key) {
            return false;
        }

        let target = self.fresh();
        let bound = self.cx.bound(trait_id, true, &[key, target]);
        if self.may_mean_other_trait(bound) || !self.cx.deduce(bound) {
            self.cx.unify(target, self.cx.unit());
            return false;
        }
        let reference = self.cx.reference(Access::Shared, target);
        self.cx.unify(query, reference)
    }

    /// The library has no form of `Borrow` for some targets, such as a path or a `dyn`.
    fn may_be_borrowed_as_target(&self, key: Ty) -> bool
        requires { HasTy self.now.cx key }
    {
        self.is_library_type(key)
            && (self.wide_access(key).is_some()
                || self.candidate(LangItem::Deref, key).is_some()
                || self.candidate(LangItem::DerefUnsized, key).is_some())
    }
}

fn two_parameters(table: &Table, bound: Ty) -> Option<(u32, u32)>
    requires { Has table.now bound }
{
    let &[first, second, ..] = table.children_at(bound) else {
        return None;
    };
    match (table.head_at(first), table.head_at(second)) {
        (Head::Parameter(query), Head::Parameter(key)) => Some((query, key)),
        _ => None,
    }
}
