// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.layout.specs.Errors use Gives };
ghost { from Rattle.layout.specs.Handles use Agrees, Meaning, value_of };
ghost { from Rattle.layout.specs.Internal.Lookups use handle_for, value_at };
ghost { from Rattle.layout.specs.Internal.Ranges use Knows, KnowsAll };
ghost { from Rattle.layout.types use concrete-Node as Node };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from RattleLanguage.Options use all as list_all };
ghost { from RattleLanguage.Target use x86_64 };
ghost { use RattleLanguage.Types };
ghost { from RattleLanguage.Types use concrete_type, lookup };
ghost { from RattleLemmas.Results use IfOk, is_ok };

use crate::concrete::Concrete;
use crate::error::Error;
use base::{Id, IdVec};
use mir::{TermIndex, Ty};
use std::marker::Model;

/// The values of an item's parameters and terms. A term with no value is harmless until it is used.
#[derive(Drop)]
pub struct Environment {
    values: IdVec<(), Result<Concrete, Error>>,
}

impl Model for Environment {
    ghost { from Rattle.layout.types use concrete-Concrete as Concrete };
    ghost { from Rattle.layout.types use error-Error as Error };

    ghost Value = { List (Result Concrete Error) };

    ghost Environment = {
        λ values. values
    };
}

impl Environment {
    #[inline]
    pub fn lookup(&self, index: TermIndex) -> Result<Concrete, Error>
        ensures value { result ≡ value_at self.now index }
        ensures agrees {
            (m : Meaning) (environment : Types.Environment)
            → Agrees m self.now environment
            → Gives result (value_of m) (lookup environment index)
        }
        ensures known { (nodes : List Node) → KnowsAll nodes self.now → IfOk result (Knows nodes) }
    {
        if index >= self.values.len() {
            return Err(Error::Malformed);
        }
        *self.values.at(Id::new(index))
    }

    #[inline(always)]
    pub fn resolve(&self, ty: Ty) -> Result<Concrete, Error>
        ensures value { result ≡ handle_for self.now ty }
        ensures agrees {
            (m : Meaning) (environment : Types.Environment)
            → Agrees m self.now environment
            → Gives result (value_of m) (concrete_type x86_64 environment (ty_of ty))
        }
        ensures known { (nodes : List Node) → KnowsAll nodes self.now → IfOk result (Knows nodes) }
    {
        match ty {
            Ty::Term(index) => self.lookup(index),
            _ => Ok(Concrete::scalar(ty)),
        }
    }

    /// An item that is missing counts as no value.
    pub fn all_have_values(&self) -> bool
        ensures { result ≡ list_all is_ok self.now }
    {
        self.values.as_slice().iter().all(|value| value.is_ok())
    }

    #[inline]
    pub(crate) fn new() -> Self
        ensures { result ≡ [] }
    {
        Environment {
            values: IdVec::new(),
        }
    }

    #[inline]
    pub(crate) fn with_capacity(capacity: usize) -> Self
        ensures { result ≡ [] }
    {
        Environment {
            values: IdVec::with_capacity(capacity),
        }
    }

    /// How many parameters and terms there are.
    #[inline]
    pub fn len(&self) -> u32
        ensures { result ≡ length self.now }
    {
        self.values.len()
    }

    #[inline]
    pub(crate) fn push(&mut self, value: Result<Concrete, Error>)
        ensures { self.new ≡ self.old ++ [ value ] }
    {
        self.values.push(value);
    }

    #[inline]
    pub(crate) fn clear(&mut self)
        ensures { self.new ≡ [] }
    {
        self.values.clear();
    }
}
