// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Brings a function's locals and terms into the draft.

ghost { from Rattle.mir.specs.Items use function_of };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, ty_of };
ghost {
  from Rattle.mir_optimizer.specs.Terms use
    AreBelow, IsInstance, IsTypeBelow, KeepsItems, Learns, StandsFor, count_of
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use Shows };
ghost { from RattleDenotation.Context use concrete, type_layout };
ghost { from RattleLanguage.Options use is_some };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLanguage.Value use Callee };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleMirOptimizer.Copying use to_caller };
ghost { from RattleMirOptimizer.Renaming use known_callee };
ghost { from std.List use List as Items, map };
ghost { from std.Option use some };

use crate::mapping::Mapping;
use crate::table::Table;
use crate::terms::{Environment, Instance, TermId, Terms};
use base::ItemId;
use mir::{Function, FunctionRef, List, Local, Operand, TermIndex, Ty};
use std::mem::{replace, swap};

/// It holds the draft's terms while it works.
#[derive(Drop)]
pub struct Renaming<'a> {
    pub terms: Terms<'a>,
    environment: Environment,
    pub first_local: Local,
    /// How many locals it has added for the function.
    pub local_count: u32,
    /// Whether each type so far has a layout. Using one that doesn't aborts, which no pass preserves.
    pub has_layouts: bool,
    ghost is_closed: { AreBelow (count_of terms) environment },
}

impl<'a> Renaming<'a> {
    ghost {
      from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use
        CalleeIn, AreTyped, HasItsTerms, terms_of
    };
    ghost {
      from Rattle.mir_optimizer.specs.Copies use
        AddsAt, AddsTyped, AreLocals, Enters, IsAt, IsEntered, Site, StaysPut, context_at,
        context_in, own_terms, sites
    };

    pub fn take(terms: &mut Terms<'a>) -> Self
        ensures { result.terms ≡ terms.old }
    {
        let blank = terms.blank();
        Renaming {
            terms: replace(terms, blank),
            environment: Table::new(),
            first_local: 0,
            local_count: 0,
            has_layouts: true,
        }
    }

    pub fn give_back(&mut self, terms: &mut Terms<'a>)
        ensures { terms.new ≡ self.old.terms }
    {
        self.environment.truncate(0);
        swap(&mut self.terms, terms);
    }

    pub fn refuse(&mut self)
        ensures learns { Learns self.old.terms self.new.terms λ _. ⊥ }
        ensures items { KeepsItems self.old.terms self.new.terms }
        ensures rest { StaysPut self.old self.new }
    {
        self.terms.refuse();
    }

    /// A function that isn't generic, as an instance.
    pub fn function(&mut self, id: ItemId) -> TermId
        ensures learns {
            Learns self.old.terms self.new.terms
              λ c. IsInstance c result (record { id = id; generic_args = [] })
        }
        ensures items { KeepsItems self.old.terms self.new.terms }
        ensures has { result < count_of self.new.terms }
    {
        self.terms.function(id)
    }

    /// Adds a function's locals. It gives `false` if the function would abort as it starts.
    pub fn enter(
        &mut self,
        function: &Function<'_>,
        instance: TermId,
        locals: &mut Table<Ty>,
    ) -> bool
        requires instance { instance < count_of self.old.terms }
        requires typed { HasItsTerms function.now }
        ensures grows { length locals.old ≤ length locals.new }
        ensures parameters { IsTrue result → length function.now.parameters ≤ length locals.new }
        ensures placed {
            IsTrue result
            → (self.new.first_local + self.new.local_count ≡ length locals.new)
              × (length locals.new < 2 ^ 32)
        }
        ensures count {
            IsTrue result
            → self.new.local_count ≡ length function.now.parameters + length function.now.variables
        }
        ensures enters {
            Enters self.old self.new locals.old locals.new λ host terms.
              IsTrue result
              → (self.new.first_local ≡ length locals.old)
                × ((callee : Callee)
                    → IsInstance (context_in host) instance callee
                    → IsEntered host
                        (function_of function.now)
                        callee.generic_args terms self.new.first_local)
        }
        ensures items { KeepsItems self.old.terms self.new.terms }
        ensures terms { IsTrue result → own_terms self.new ≡ terms_of function.now }
        ensures typed { AddsTyped self.old self.new locals.old locals.new }
    {
        let Some(environment) = self.terms.instantiate(&function.generics, instance) else {
            return false;
        };
        self.environment = environment;
        let first = locals.len();
        self.first_local = first;
        let is_added = self.add_header(function, locals);
        self.local_count = locals.len() - first;
        is_added
    }

    /// The instance that a call reaches, unless that depends on a pointer or a table.
    pub fn callee(&mut self, name: &FunctionRef<'_>) -> Option<Instance>
        requires { CalleeIn (own_terms self.old) (function_ref_of name.now) }
        ensures learns {
            Shows sites self.old self.new λ w. IfSome result λ it.
              (callee : Callee) × (known_callee (context_at w) (function_ref_of name.now)
                ≡ some callee)
              × StandsFor (context_in w.host) it callee
        }
        ensures rest { StaysPut self.old self.new }
        ensures items { KeepsItems self.old.terms self.new.terms }
        ensures has { IfSome result λ it. it.term < count_of self.new.terms }
    {
        self.terms.callee(name, &self.environment)
    }

    fn add_header(&mut self, function: &Function<'_>, locals: &mut Table<Ty>) -> bool
        requires first { self.old.first_local ≡ length locals.old }
        requires typed { HasItsTerms function.now × (own_terms self.old ≡ terms_of function.now) }
        ensures grows { length locals.old ≤ length locals.new }
        ensures parameters { IsTrue result → length function.now.parameters ≤ length locals.new }
        ensures count {
            IsTrue result
            → length locals.new
              ≡ length locals.old + length function.now.parameters + length function.now.variables
        }
        ensures types {
            AddsAt self.old self.new locals.old locals.new λ w.
              IsTrue result
              → AreLocals w w.first
                  (map ty_of function.now.parameters ++ map ty_of function.now.variables)
                × (is_some (type_layout (context_at w) (ty_of function.now.result)) ≡ true)
        }
        ensures rest { StaysPut self.old self.new }
        ensures items { KeepsItems self.old.terms self.new.terms }
        ensures typed { AddsTyped self.old self.new locals.old locals.new }
    {
        let first = self.first_local;
        let Some(middle) = self.add_locals(first, function.parameters.clone(), locals) else {
            return false;
        };
        let Some(_end) = self.add_locals(middle, function.variables.clone(), locals) else {
            return false;
        };
        self.has_layout(function.result)
    }

    /// Gives the local after these.
    fn add_locals(
        &mut self,
        first: Local,
        mut tys: List<'_, Ty>,
        locals: &mut Table<Ty>,
    ) -> Option<Local>
        requires first { first ≡ length locals.old }
        requires typed { AreTyped (own_terms self.old) tys }
        ensures grows { length locals.old ≤ length locals.new }
        ensures next {
            IfSome result λ next. (next ≡ length locals.new) × (next ≡ first + length tys)
        }
        ensures types {
            AddsAt self.old self.new locals.old locals.new λ w. IfSome result λ next.
              (rest : Items Syntax.Ty)
              → AreLocals w next rest
              → AreLocals w first (map ty_of tys ++ rest)
        }
        ensures rest { StaysPut self.old self.new }
        ensures items { KeepsItems self.old.terms self.new.terms }
        ensures typed { AddsTyped self.old self.new locals.old locals.new }
    {
        let mut local = first;
        while let Some(ty) = tys.next() {
            let Some(next) = self.add_local(ty, locals) else {
                return None;
            };
            local = next;
        }
        Some(local)
    }

    /// Gives the local after it, if its type has a layout.
    fn add_local(&mut self, ty: Ty, locals: &mut Table<Ty>) -> Option<Local>
        requires { IsTypeBelow (own_terms self.old) ty }
        ensures grows { length locals.old ≤ length locals.new }
        ensures next {
            IfSome result λ next. (next ≡ length locals.old + 1) × (next ≡ length locals.new)
        }
        ensures ty {
            AddsAt self.old self.new locals.old locals.new
              λ w. IfSome result λ _. AreLocals w (length locals.old) [ ty_of ty ]
        }
        ensures rest { StaysPut self.old self.new }
        ensures items { KeepsItems self.old.terms self.new.terms }
        ensures typed { AddsTyped self.old self.new locals.old locals.new }
    {
        let closed = self.closed(ty);
        if !self.terms.has_layout(closed) {
            return None;
        }
        locals.push(closed);
        Some(locals.len())
    }

    #[inline]
    fn has_layout(&mut self, ty: Ty) -> bool
        requires { IsTypeBelow (own_terms self.old) ty }
        ensures learns {
            Shows sites self.old self.new
              λ w. IsTrue result → is_some (type_layout (context_at w) (ty_of ty)) ≡ true
        }
        ensures rest { StaysPut self.old self.new }
        ensures items { KeepsItems self.old.terms self.new.terms }
    {
        let closed = self.closed(ty);
        self.terms.has_layout(closed)
    }

    #[inline]
    fn closed(&self, ty: Ty) -> Ty
        requires { IsTypeBelow (own_terms self.now) ty }
        ensures value {
            (w : Site)
            → IsAt w self.now
            → concrete (context_at w) (ty_of ty) ≡ concrete (context_in w.host) (ty_of result)
        }
        ensures typed { IsTypeBelow (count_of self.now.terms) result }
    {
        match ty {
            Ty::Term(index) => self.terms.to_ty(self.environment.item(index)),
            _ => ty,
        }
    }
}

impl<'a> Mapping for Renaming<'a> {
    ghost {
      from Rattle.mir_optimizer.specs.Copies use
        guest_at, maps_by, reads_own, renaming_scope, sites, writes_closed
    };

    ghost maps = { maps_by sites (λ w. w.host) λ w. guest_at w to_caller };

    ghost table = { λ (it : Self). it.terms };

    ghost scoping = { renaming_scope };

    ghost reading = { reads_own λ (it : Self). it };

    ghost typing = { writes_closed λ (it : Self). it };

    #[inline]
    fn operand(&mut self, operand: Operand) -> Operand {
        match operand {
            Operand::Copy(local) => Operand::Copy(self.local(local)),
            Operand::Constant(ty, bits) => Operand::Constant(self.ty(ty), bits),
            Operand::WideConstant(ty, bits) => Operand::WideConstant(self.ty(ty), bits),
        }
    }

    #[inline]
    fn local(&mut self, local: Local) -> Local {
        self.first_local + local
    }

    #[inline]
    fn ty(&mut self, ty: Ty) -> Ty {
        let closed = self.closed(ty);
        self.has_layouts &= self.terms.has_layout(closed);
        closed
    }

    fn term(&mut self, index: TermIndex) -> TermIndex {
        self.environment.item(index)
    }
}
