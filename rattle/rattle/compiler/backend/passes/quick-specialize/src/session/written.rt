// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The code of the latest function or instance.

use super::Session;
use crate::code::{Code, Store};
use crate::table::Span;
use crate::terms::TermId;
use base::ItemId;
use mir::PackedFunction;

/// The code lasts as long as this does.
#[derive(Drop)]
pub struct Written<'w, 'a> {
    session: &'w mut Session<'a>,
    code: Code,
    ghost is_latest: { session.old.parts.latest ≡ Some code },
}

impl<'w, 'a> Written<'w, 'a> {
    ghost { from Rattle.specializer.specs.Valid.Lender use IsValidLender };
    ghost { from Rattle.specializer.specs.Internal.Summary use HoldsOfTypes };
    ghost { from Rattle.specializer.specs.Session use IsNumberOf, lender_of };
    ghost { from Rattle.specializer.specs.Handles use SameCode, specializer_in };
    ghost {
      from Rattle.specializer.specs.Session use
        IsCallee, IsServing, IsTerm, LaysOut, Names, Packs, Places, Stays, Summarizes
    };
    ghost { from RattleLemmas.Options use IfSome };

    #[never_panics]
    pub(super) fn new<level l>(session: &'w mut Session<'a>, code: Code) -> Self
    where
        l >= 1,
        logic l
        requires { session.old.parts.latest ≡ Some code }
        ensures same_reference { result.session.new ≡ session.new }
        ensures is { (result.session.old ≡ session.old) × (result.code ≡ code) }
    {
        Written { session, code }
    }

    #[total]
    pub fn code<level l>(&self) -> Code
    where
        l >= 1,
        logic l
        ensures { result ≡ self.now.code }
    {
        self.code
    }

    #[total]
    pub fn store<level l>(&self) -> &Store<'a>
    where
        l >= 1,
        logic l
        ensures { result.now ≡ (specializer_in self.now).b.store }
    {
        self.session.parts.specializer.store()
    }

    /// Ask it only about a `ShapeId` itself.
    #[total]
    pub fn layouts<level l>(&self) -> &layout::Layouts<'a>
    where
        l >= 1,
        logic l
        ensures { result.now ≡ (specializer_in self.now).b.terms.layouts }
    {
        self.session.parts.specializer.layouts()
    }

    /// The value of a term that the code names, if it is a constant.
    #[never_panics]
    pub fn number<level l>(&self, term: TermId) -> u64
    where
        l >= 1,
        logic l
        requires {
            (count : ℕ)
            → HoldsOfTypes (specializer_in self.now).b.store self.now.code (λ it. it < count)
            → term < count
        }
        ensures { IsNumberOf (specializer_in self.now) term result }
    {
        self.session.show_served();
        self.session.parts.specializer.number(term)
    }

    /// Whether the function that was packed last may refer to a generic one.
    #[never_panics]
    pub fn calls_shared(&self) -> bool {
        self.session.parts.specializer.calls_shared()
    }

    /// Only proofs need this.
    #[never_panics]
    pub fn show<level l>(&mut self)
    where
        l >= 1,
        logic l
        ensures same {
            SameCode self.old self.new × (self.new.session.old.parts ≡ self.old.session.old.parts)
        }
        ensures serves { IsServing self.old.session.old }
        ensures lends { IsValidLender (lender_of self.old.session.old) }
    {
        let session = &mut *self.session;
        session.show_served();
    }

    #[never_panics]
    pub fn pack<level l>(&mut self) -> PackedFunction
    where
        l >= 1,
        logic l
        ensures same { SameCode self.old self.new }
        ensures stays { Stays self.old.session.old self.new.session.old }
        ensures packs { Packs self.old.session.old self.new.session.old self.old.code result }
    {
        let (code, session) = (self.code, &mut *self.session);
        session.show_served();
        let found = session.parts.specializer.pack(&code);
        session.parts.seal();
        found
    }

    /// It has the code's parameters and result, and does nothing.
    #[never_panics]
    pub fn header<level l>(&mut self) -> PackedFunction
    where
        l >= 1,
        logic l
        ensures same { SameCode self.old self.new }
        ensures stays { Stays self.old.session.old self.new.session.old }
    {
        let (code, session) = (self.code, &mut *self.session);
        session.show_served();
        let found = session.parts.specializer.header(&code);
        session.parts.seal();
        found
    }

    /// It has the code's header and terms, each type as a variable, and a call for each name.
    /// Code that needs tables has none.
    #[never_panics]
    pub fn summary<level l>(&mut self) -> Option<PackedFunction>
    where
        l >= 1,
        logic l
        ensures same { SameCode self.old self.new }
        ensures stays { Stays self.old.session.old self.new.session.old }
        ensures shows { IfSome result (Summarizes self.old.session.old self.old.code) }
    {
        let (code, session) = (self.code, &mut *self.session);
        session.show_served();
        let found = session.parts.specializer.summary(&code);
        session.parts.seal();
        found
    }

    /// The function that a call names, and its generic arguments. This queues an instance.
    #[never_panics]
    pub fn name_callee<level l>(&mut self, term: TermId) -> (ItemId, Span)
    where
        l >= 1,
        logic l
        requires { IsCallee self.old.session.old term }
        ensures same { SameCode self.old self.new }
        ensures stays { Stays self.old.session.old self.new.session.old }
        ensures names { Names self.old.session.old self.new.session.old term result.0 result.1.len }
    {
        let session = &mut *self.session;
        session.show_served();
        let found = session.parts.specializer.name_callee(term);
        session.parts.seal();
        found
    }

    /// `None` for a term that is no type, or has no layout.
    #[inline(always)]
    #[never_panics]
    pub fn laid_out<level l>(&mut self, ty: TermId) -> Option<layout::ShapeId>
    where
        l >= 1,
        logic l
        requires { IsTerm self.old.session.old ty }
        ensures same { SameCode self.old self.new }
        ensures stays { Stays self.old.session.old self.new.session.old }
        ensures shape { IfSome result (LaysOut self.old.session.old self.new.session.old ty) }
    {
        let session = &mut *self.session;
        session.show_served();
        let found = session.parts.specializer.laid_out(ty);
        session.parts.seal();
        found
    }

    /// Where a field starts. `None` for a term that is no type with such a field.
    #[inline(always)]
    #[never_panics]
    pub fn offset<level l>(&mut self, ty: TermId, variant: u32, index: u32) -> Option<u64>
    where
        l >= 1,
        logic l
        requires { IsTerm self.old.session.old ty }
        ensures same { SameCode self.old self.new }
        ensures stays { Stays self.old.session.old self.new.session.old }
        ensures offset {
            IfSome result (Places self.old.session.old self.new.session.old ty variant index)
        }
    {
        let session = &mut *self.session;
        session.show_served();
        let found = session.parts.specializer.offset(ty, variant, index);
        session.parts.seal();
        found
    }
}
