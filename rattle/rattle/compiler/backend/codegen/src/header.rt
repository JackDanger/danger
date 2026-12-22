// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a caller's code depends on.

use crate::Named;
use crate::convention::Callee;
use layout::{Items, Layouts, Missing};
use mir::{Function, PackedFunction, Ty};
use object::{Declaration, Symbol};
use x64_backend::Signature;

#[derive(Drop)]
pub struct Header {
    function: Named<PackedFunction>,
    signature: Signature,
    /// If its layouts gave up, the function's own code may expect another signature.
    gave_up: bool,
}

impl Header {
    /// Pass the function without its body, which would become part of its interface.
    #[never_panics]
    pub fn new<'a, S: Items<'a>>(
        function: Named<PackedFunction>,
        items: &mut S,
    ) -> Result<Self, Missing> {
        let (signature, gave_up) = signature_of(&function.item().get(), items)?;
        Ok(Header {
            function,
            signature,
            gave_up,
        })
    }

    #[never_panics]
    pub(crate) fn name(&self) -> &base::Name {
        self.function.name()
    }

    #[never_panics]
    pub(crate) fn signature(&self) -> &Signature {
        &self.signature
    }

    /// For a build in which nothing compares it with the function's own.
    #[never_panics]
    pub(crate) fn certain_signature(&self) -> Option<&Signature> {
        if self.gave_up {
            None
        } else {
            Some(&self.signature)
        }
    }

    #[never_panics]
    pub(crate) fn as_callee(&self) -> Callee<'_> {
        Callee {
            id: self.function.id(),
            name: self.function.name(),
            signature: &self.signature,
        }
    }

    /// It holds the function's type, for the linker to compare.
    #[never_panics]
    pub fn declare(&self, symbol: Symbol) -> Declaration {
        Declaration::new(
            symbol,
            self.name().clone(),
            encoding::to_bytes(self.function.item()),
        )
    }

    #[total]
    pub fn is_same(&self, other: &Self) -> bool {
        self.function.id() == other.function.id()
            && self.function.name() == other.function.name()
            && self.function.item().is_same(other.function.item())
            && self.signature.is_same(&other.signature)
            && self.gave_up == other.gave_up
    }
}

#[never_panics]
fn signature_of<'a, S: Items<'a>>(
    function: &Function<'_>,
    items: &mut S,
) -> Result<(Signature, bool), Missing> {
    let layouts = if passes_a_term(function) {
        Layouts::new(&function.generics, items)?
    } else {
        Layouts::with_capacity(0)
    };
    let signature = Signature::new(function.parameters.clone(), function.result, &layouts);
    Ok((signature, layouts.gave_up()))
}

/// If not, it passes only scalars and generic parameters, which need no layouts.
#[never_panics]
fn passes_a_term(function: &Function<'_>) -> bool {
    let count = function.generics.parameter_count;
    for ty in function.parameters.clone() {
        if matches!(ty, Ty::Term(index) if index >= count) {
            return true;
        }
    }
    matches!(function.result, Ty::Term(index) if index >= count)
}
