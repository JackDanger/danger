// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a direct call passes values. The declared types decide, so a body can't change it.

ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.x64_backend.specs.Emits use HasSignatures };
ghost { from Rattle.x64_backend.specs.Inputs use AreFrom, signature_for };
ghost { from Rattle.x64_backend.specs.Meaning use passing_from, repr_from, signature_from };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan, passing_of, returning_of };
ghost { from Rattle.x64_refinement.specs.Internal.Layouts use shapes_of };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.List use map };
ghost { from std.Option use some };

use crate::frame::{Repr, Scalar};
use base::ItemId;
use layout::Layouts;
use mir::{Body, Function, FunctionRef, List, Preorder, Statement, Ty};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Passing {
    Nothing,
    Word,
    TwoWords,
    Float,
    Address,
    /// Three to seven of them, for results only.
    ManyWords(u8),
}

impl Passing {
    #[inline(always)]
    pub(crate) fn of(repr: Repr) -> Passing
        ensures { passing_from result ≡ passing_of (repr_from repr) }
    {
        match repr {
            Repr::Unit | Repr::Fixed(0, _) => Passing::Nothing,
            Repr::Scalar(Scalar::Float(_)) => Passing::Float,
            Repr::Scalar(_) | Repr::Fixed(1..=8, _) => Passing::Word,
            Repr::Fixed(9..=16, _) => Passing::TwoWords,
            _ => Passing::Address,
        }
    }

    #[inline(always)]
    pub(crate) fn of_result(repr: Repr) -> Passing
        ensures { passing_from result ≡ returning_of (repr_from repr) }
    {
        match repr {
            Repr::Fixed(size @ 17..=56, _) => Passing::ManyWords(size.div_ceil(8) as u8),
            other => Passing::of(other),
        }
    }
}

#[derive(Drop)]
pub struct Signature {
    parameters: Vec<Passing>,
    result: Passing,
}

impl Signature {
    pub fn new(parameters: List<'_, Ty>, returns: Ty, layouts: &Layouts<'_>) -> Signature
        ensures {
            signature_from result
            ≡ signature_for (shapes_of layouts.now) (map ty_of parameters) (ty_of returns)
        }
    {
        let mut passed = Vec::with_capacity(parameters.len());
        for ty in parameters {
            passed.push(Passing::of(Repr::of(ty, layouts)));
        }

        Signature {
            parameters: passed,
            result: Passing::of_result(Repr::of(returns, layouts)),
        }
    }

    #[total]
    pub fn parameters(&self) -> &[Passing]
        ensures { result.now ≡ self.now.parameters }
    {
        &self.parameters
    }

    pub fn result(&self) -> Passing
        ensures { result ≡ self.now.result }
    {
        self.result
    }

    #[total]
    pub fn is_same(&self, other: &Signature) -> bool
        ensures { IsTrue result → signature_from self.now ≡ signature_from other.now }
    {
        self.parameters() == other.parameters() && self.result == other.result
    }
}

/// The signatures of the generic functions that a body calls directly. For any other callee, the
/// caller's own types are the declared ones.
#[derive(Drop)]
pub struct Signatures<'a> {
    sorted: Vec<(ItemId, &'a Signature)>,
}

impl<'a> Signatures<'a> {
    pub fn new() -> Signatures<'a>
        ensures { (known : _) → AreFrom known result }
    {
        Signatures { sorted: Vec::new() }
    }

    pub fn insert(&mut self, id: ItemId, signature: &'a Signature)
        ensures {
            (known : _)
            → AreFrom known self.old
            → known id ≡ some (signature_from signature.now)
            → AreFrom known self.new
        }
    {
        let position = self.position(id);
        self.sorted.insert(position, (id, signature));
    }

    pub fn get(&self, id: ItemId) -> Option<&'a Signature>
        ensures {
            (plan : Plan) (found : _)
            → result ≡ Some found
            → HasSignatures plan self.now
            → plan.signatures id ≡ some (signature_from found.now)
        }
    {
        match self.sorted.get(self.position(id)) {
            Some(&(own, signature)) if own == id => Some(signature),
            _ => None,
        }
    }

    fn position(&self, id: ItemId) -> usize
        ensures { result ≤ length self.now.sorted }
    {
        let (mut low, mut high) = (0, self.sorted.len());
        while low < high {
            let middle = low + (high - low) / 2;
            if self.sorted[middle].0.to_bits() < id.to_bits() {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        low
    }
}

/// The functions whose signatures `compile` will look up. One may be listed more than once.
pub fn generic_callees(function: &Function<'_>) -> Vec<ItemId> {
    let mut callees = Vec::new();

    // A generic argument is a parameter or a term.
    if function.generics.parameter_count > 0 || function.generics.terms.len() > 0 {
        add_generic_callees(function.body.clone(), &mut callees);
    }
    callees
}

fn add_generic_callees(body: Body<'_>, callees: &mut Vec<ItemId>) {
    let mut walk = Preorder::new(body, ());
    while let Some((statement, ())) = walk.next() {
        match statement {
            Statement::Call(_, FunctionRef::Function(id, generic_args), _)
                if generic_args.len() > 0 => { callees.push(id) }
            // Not `WithWitness`, whose calls need no signature.
            Statement::WithStorage(..)
            | Statement::Cond(..)
            | Statement::Switch(..)
            | Statement::Block(_)
            | Statement::Loop(_) => walk.enter(&statement, ()),
            _ => {}
        }
    }
}
