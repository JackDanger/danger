// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the checker reads.

pub mod homes;

ghost { from Rattle.body.specs.Ranges use HasPlace, HasType };
ghost { from Rattle.body.specs.Reading use read };
ghost { from Rattle.body.specs.Typing use IsWellTyped };
ghost { from Rattle.borrowck.specs.Ids.Body use body_of };
ghost { from Rattle.borrowck.specs.Ids.Closures use InheritsFrom };
ghost { from Rattle.known.specs.Calls use IsReached };
ghost { from Rattle.known.specs.World use reach_of };
ghost { from Rattle.types.specs.Views use world_of };
ghost { from RattleLemmas.Options use IsSomeAnd };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from native.List use get_elem? as slice_get };

use crate::closures::PassedBounds;
use crate::regions::Instance;
use crate::walk::opened::Chosen;
use crate::witnesses::Written;
use crate::witnesses::headers::impl_around;
use base::ItemId;
use body::{Arguments, Place, Ranged};
pub use known::{Hidden, Home, Known, Scope};
use types::{Access, Head, Item, LangItem, Table, Ty};

#[derive(Clone, Copy)]
pub struct Context<'a> {
    pub scope: Scope<'a>,
    pub function: Ranged<'a>,
    pub is_async: bool,
    /// Whether it is a closure's body or method, which often passes bounds on.
    pub is_local: bool,
    pub is_closure_as_function: bool,
    /// Whether it returns the real types where its result has an `impl Trait`.
    pub hides_result: bool,
    pub chosen: Chosen,
    pub impl_around: Option<&'a Item>,
    pub closures: &'a PassedBounds,
    pub ghost has_its_table: { scope.table.now ≡ (read function).table },
    pub ghost has_its_generics: { scope.generics.now ≡ (read function).generics },
    pub ghost is_typed: {
        IsWellTyped (world_of scope.items.items.now scope.items.local.now) (read function)
    },
    pub ghost has_inherited: {
        All (InheritsFrom (length (read function).generics.lifetimes)) closures.now
    },
    pub ghost is_reached: {
        IsReached
          (reach_of scope.items.items.now scope.items.marks.now.value scope.items.local.now)
          (read function)
    },
}

impl<'a> Context<'a> {
    ghost { from Rattle.body.specs.Ranges use HasArguments };
    ghost { from Rattle.body.specs.Storage use within };
    ghost { from Rattle.borrowck.specs.Ids.Body use body_of };
    ghost { from Rattle.known.specs.Scopes use IsDeclaredIn, reach_by, seen_by };
    ghost { from Rattle.borrowck.specs.Internal.Known.Scopes use IsWritten, Suits };

    pub fn new(
        items: Known<'a>,
        id: ItemId,
        function: Ranged<'a>,
        closures: &'a PassedBounds,
    ) -> Self
        requires typed { IsWellTyped (seen_by items) (read function) }
        requires closures {
            All (InheritsFrom (length (read function).generics.lifetimes)) closures.now
        }
        requires reached { IsReached (reach_by items) (read function) }
        ensures function { result.function ≡ function }
        ensures items { result.scope.items ≡ items }
    {
        let local = items.find_local(id);
        Context {
            scope: Scope::tested(items, function.table(), function.generics()),
            function,
            is_async: items.is_async(id),
            is_local: local.is_some(),
            is_closure_as_function: matches!(local, Some(it) if it.name() == body::CLOSURE_AS_FUNCTION),
            hides_result: items.has_real_types() && local.is_none(),
            chosen: Chosen::new(items.find(id), function.generics()),
            impl_around: impl_around(items, id),
            closures,
        }
    }

    #[inline]
    pub fn table(&self) -> &'a Table
        ensures { result.now ≡ (body_of self.now).table }
    {
        self.scope.table
    }

    #[inline]
    pub fn type_of(&self, place: Place) -> Ty
        requires { HasPlace (body_of self.now) place }
        ensures has { HasType (body_of self.now) result }
        ensures value {
            IsSomeAnd
              (slice_get (body_of self.now).tables.places.entries place.field-0)
              λ it. result ≡ it.ty
        }
    {
        self.function.places().ty(place)
    }

    /// A callee's arguments, which are read at the function's own instance.
    #[inline]
    pub fn written(&self, arguments: Arguments, own: Instance) -> Written<'a>
        requires has { HasArguments (body_of self.now) arguments }
        requires suits { Suits own self.now.scope.generics.now }
        ensures reads { IsWritten self.now.scope result }
        ensures home {
            (result.home.table.now ≡ self.now.scope.table.now)
            × (result.home.generics.now ≡ self.now.scope.generics.now)
        }
        ensures declared { IsDeclaredIn result.home }
        ensures within { result.within ≡ own }
        ensures terms {
            result.terms.now ≡ within (body_of self.now).tables.types arguments.terms
        }
        ensures lifetimes {
            result.lifetimes.now ≡ within
              (body_of self.now).tables.lifetimes
              arguments.lifetimes
        }
    {
        Written {
            home: self.scope.home(),
            within: own,
            lifetimes: self.function.lifetimes(arguments),
            terms: self.function.terms(arguments),
        }
    }

    /// A `Box<dyn ..>` has none.
    pub fn access_of_wide_pointer(&self, ty: Ty) -> Option<Access>
        requires { HasType (body_of self.now) ty }
    {
        let Head::Named(id) = self.scope.head(self.scope.home(), ty) else {
            return None;
        };
        match self.scope.items.item(id).lang()? {
            LangItem::RefSlice | LangItem::RefDyn => Some(Access::Shared),
            LangItem::MutSlice | LangItem::MutDyn | LangItem::PinDyn => Some(Access::Unique),
            _ => None,
        }
    }

    pub fn has_written_drop(&self, place: Place) -> bool
        requires { HasPlace (body_of self.now) place }
    {
        match self.scope.head(self.scope.home(), self.type_of(place)) {
            Head::Named(id) => self.scope.items.data(id).1.has_written_drop(),
            _ => false,
        }
    }
}
