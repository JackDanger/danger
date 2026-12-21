// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The sizes of an instance's types.

ghost { from Rattle.mir_library.specs.Ordered use HasTermsInOrder };
ghost { from Rattle.mir_optimizer.specs.Terms use AreBelow, IsTypeBelow, count_of };
ghost { from RattleLemmas.Options use IfSome };

use super::fields::term_size;
use super::{Environment, Head, TermId, Terms};
use mir::{Format, Generics, Ty};
use std::mem::{replace, swap};

/// It holds the table while it works.
#[derive(Drop)]
pub struct Sizes<'a> {
    table: Terms<'a>,
    environment: Environment,
    ghost is_closed: { AreBelow (count_of table) environment },
}

impl<'a> Sizes<'a> {
    /// `None` if a term has no value.
    pub fn take(table: &mut Terms<'a>, generics: &Generics<'_>, instance: TermId) -> Option<Self>
        requires instance { instance < count_of table.old }
        requires in_order { HasTermsInOrder generics.now }
        ensures {
            IfSome result
              λ it. length it.environment ≡ generics.now.parameter_count + length generics.now.terms
        }
    {
        let environment = table.instantiate(generics, instance)?;
        let blank = table.blank();
        Some(Sizes {
            table: replace(table, blank),
            environment,
        })
    }

    pub fn count(&self) -> u32
        ensures { result ≡ length self.now.environment }
    {
        self.environment.len()
    }

    pub fn give_back(mut self, table: &mut Terms<'a>) {
        self.environment.truncate(0);
        swap(&mut self.table, table);
    }

    pub fn is_vector(&self, ty: Ty) -> bool
        requires { IsTypeBelow (length self.now.environment) ty }
    {
        let Ty::Term(index) = ty else {
            return false;
        };
        matches!(self.table.head(self.environment.item(index)), Head::Simd(_))
    }

    /// In bytes, or `None` if the type has no layout.
    pub fn of(&mut self, ty: Ty) -> Option<u64>
        requires { IsTypeBelow (length self.old.environment) ty }
        ensures { self.new.environment ≡ self.old.environment }
    {
        match ty {
            Ty::Term(index) => Some(
                term_size(&mut self.table, self.environment.item(index))?.bytes,
            ),
            Ty::Unit => Some(0),
            Ty::Bool => Some(1),
            Ty::Int(int) => Some(int.width() as u64 / 8),
            Ty::Float(Format::Binary32) | Ty::MaybeNan(Format::Binary32) => Some(4),
            _ => Some(8),
        }
    }
}
