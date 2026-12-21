// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function while it is being optimized, apart from its body.

use crate::table::Table;
use crate::terms::Terms;
use mir::{Local, Ty};
use mir_library::Declarations;

#[derive(Drop)]
pub struct Draft<'a> {
    pub terms: Terms<'a>,
    /// The parameters come first. Passes only add locals, and unused ones are dropped at the end.
    pub locals: Table<Ty>,
    pub parameter_count: u32,
    pub result: Ty,
}

impl<'a> Draft<'a> {
    pub fn new(declarations: &'a Declarations) -> Self
        ensures { result.terms.0 ≡ declarations.now.items }
    {
        Draft {
            terms: Terms::new(declarations),
            locals: Table::new(),
            parameter_count: 0,
            result: Ty::Unit,
        }
    }

    #[inline]
    pub fn fresh(&mut self, ty: Ty) -> Local
        ensures local { result ≡ length self.old.locals }
        ensures draft { self.new ≡ record self.old { locals = self.old.locals ++ [ ty ] } }
    {
        self.locals.push(ty)
    }
}
