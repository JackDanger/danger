// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The library's items that a body uses without naming them.

ghost {
  from Rattle.elaborate.specs.Internal.Typing use
    Extends, HasAnyTy, HasFunction, HasId, HasMethod, HasTrait, HasTy, HasTys, NamesData
};
ghost { from RattleLemmas.Options use IfSome };

use crate::Error;
use crate::context::Context;
use base::{ItemId, SmallVec, Span};
use types::{Access, Head, ItemKind, LangItem, Lifetime, Receiver, Ty};

/// The first method of a trait that the compiler knows.
#[derive(Clone, Copy)]
pub(crate) struct TraitMethod {
    pub(crate) trait_id: ItemId,
    pub(crate) id: ItemId,
    pub(crate) receiver: Receiver,
}

impl TraitMethod {
    /// The kind of reference by which it takes `self`, unless it takes the value itself.
    pub fn passing(self) -> Option<Access> {
        match self.receiver {
            Receiver::Reference(access) => Some(access),
            Receiver::Value => None,
        }
    }
}

// These report an error if the library lacks what they ask for.
impl Context<'_> {
    /// It is `()` after an error.
    pub fn lang_type(
        &mut self,
        span: Span,
        lang: LangItem,
        lifetimes: &[Lifetime],
        argument: Ty,
    ) -> Ty
        requires known { HasTy self.old.types argument × NamesData lang }
        ensures typed { Extends self.old.types self.new.types × HasTy self.new.types result }
    {
        match self.required(span, lang) {
            Some(id) => self.types.make(Head::Named(id), lifetimes, &[argument]),
            None => self.types.unit(),
        }
    }

    pub fn lang_method(&mut self, span: Span, lang: LangItem) -> Option<TraitMethod>
        ensures typed {
            Extends self.old.types self.new.types × IfSome result (HasMethod self.new.types)
        }
    {
        let trait_id = self.required(span, lang)?;
        self.method_of(span, trait_id)
    }

    pub fn method_of(&mut self, span: Span, trait_id: ItemId) -> Option<TraitMethod>
        requires known { HasId self.old.types trait_id }
        ensures typed {
            Extends self.old.types self.new.types × IfSome result (HasMethod self.new.types)
        }
    {
        let id = self.first_method(span, trait_id)?;
        let Some(receiver) = self.types.signature(id).receiver() else {
            self.report(span, Error::MissingMethod(trait_id));
            return None;
        };
        Some(TraitMethod {
            trait_id,
            id,
            receiver,
        })
    }

    /// A trait's first method, which needn't take `self`, and its generic arguments.
    pub fn method(
        &mut self,
        span: Span,
        trait_id: ItemId,
        self_ty: Ty,
        other: Option<Ty>,
    ) -> Option<(ItemId, SmallVec<Ty>)>
        requires known {
            HasTy self.old.types self_ty
            × HasAnyTy self.old.types other
            × HasId self.old.types trait_id
        }
        ensures typed {
            Extends self.old.types self.new.types × IfSome result (λ it. HasTys self.new.types it.1)
        }
    {
        let id = self.first_method(span, trait_id)?;
        let Some(arguments) = self.method_arguments(id, self_ty, other) else {
            self.report(span, Error::Unimplemented(trait_id, self_ty));
            return None;
        };
        Some((id, arguments))
    }

    /// The type checker may have inferred another impl than a search finds, or taken a type from `Deref`
    /// that `DerefMut` doesn't share. So a method that is found here has to give the type that it expected.
    pub fn check_result(&mut self, span: Span, method: ItemId, arguments: &[Ty], expected: Ty)
        requires known { HasTys self.old.types arguments.now × HasTy self.old.types expected }
        ensures typed { Extends self.old.types self.new.types }
    {
        let mut goals = Vec::new();
        if let Some(item) = self.types.find(method)
            && let Some(signature) = item.ty()
            && let Some(&written) = item.table().children_at(signature).first()
        {
            let result = self
                .types
                .instantiate_counting(item, written, arguments, &mut goals);
            if self.solve_all(goals) && self.types.unify(result, expected) {
                return;
            }
        }
        self.report(span, Error::OtherImpl);
    }

    fn first_method(&mut self, span: Span, trait_id: ItemId) -> Option<ItemId>
        requires known { HasId self.old.types trait_id }
        ensures typed {
            Extends self.old.types self.new.types
            × IfSome result (λ id. HasTrait self.new.types trait_id × HasFunction self.new.types id)
        }
    {
        if let ItemKind::Trait(it) = self.types.item(trait_id).kind()
            && let Some(&id) = it.methods().first()
        {
            return Some(id);
        }
        self.report(span, Error::MissingMethod(trait_id));
        None
    }
}
