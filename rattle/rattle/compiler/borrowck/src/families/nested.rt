// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bindings inside one another, which give a value to a part of a supertrait.

ghost {
  from Rattle.borrowck.specs.Ids.Tables use
    Grows, HasEvidence, IsArgument, assumed_in, role_in, world
};
ghost {
  from Rattle.borrowck.specs.Internal.Known.Nested use EndsAt, IsInnermost, Leads, ShowsInside
};
ghost { from Rattle.borrowck.specs.Internal.Known.Roles use Fixes };
ghost { from Rattle.borrowck.specs.Internal.Known.Scopes use Fits, Supplies, shown_in };
ghost { from Rattle.borrowck.specs.Internal.Known.Witnesses use Witnesses };
ghost { from Rattle.known.specs.Scopes use CanRead };
ghost { from Rattle.known.specs.Witnesses use EndsInWitness };
ghost { from Rattle.types.specs.Arity use HasChild };
ghost { from Rattle.types.specs.Table use node_at };
ghost { from Rattle.types.types use head-Head as Head };
ghost { from RattleLemmas.Options use IsSome };

use crate::context::{Home, Scope, homes};
use crate::ids::EvidenceId;
use crate::regions::{Argument, Instance, Relations, first_part};
use stack::Stack;
use types::{Head, Ty};

/// The last binding of a chain.
#[derive(Drop)]
pub struct Innermost {
    pub binding: Ty,
    pub index: u32,
    /// The indices of the bindings around it, with the nearest on top.
    pub supertraits: Stack<u32>,
}

/// Unless `enters_generic`, a binding of a generic associated type ends the chain.
#[inline]
pub fn innermost(
    scope: &Scope<'_>,
    home: Home<'_>,
    outer: Ty,
    outer_index: u32,
    enters_generic: bool,
) -> Innermost
    requires reads { CanRead scope.now home outer }
    requires head { (node_at home.table.now outer).head ≡ Head.Binding outer_index }
    requires value { HasChild home.table.now outer }
    ensures { IsInnermost home.table.now outer enters_generic result }
{
    let (mut binding, mut index, mut supertraits) = (outer, outer_index, Stack::new());
    'inward: loop {
        let value = first_part(home.table, binding);
        if let Head::Binding(inner) = scope.head(home, value)
            && (enters_generic || !home.table.is_generic_binding_at(binding))
        {
            supertraits.push(index);
            (binding, index) = (value, inner);
        } else {
            return Innermost {
                binding,
                index,
                supertraits,
            };
        }
    }
}

/// Puts the argument for an innermost binding inside each supertrait.
#[inline]
pub fn wrap(relations: &mut Relations, mut supertraits: Stack<u32>, inner: Argument) -> Argument
    requires { IsArgument relations.old.tables inner }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IsArgument relations.new.tables result }
    ensures shown { assumed_in inner ≡ None → assumed_in result ≡ None }
    ensures fixes {
        (trait last : ℕ)
        → Leads (world relations.old.tables) trait supertraits last
        → Fixes
            (world relations.old.tables)
            relations.old.tables.rows last
            (role_in relations.old.tables inner)
        → Fixes
            (world relations.new.tables)
            relations.new.tables.rows trait
            (role_in relations.new.tables result)
    }
{
    let mut argument = inner;
    while let Some(index) = supertraits.pop() {
        argument = Argument::FixedIn(index, relations.tables.push_argument(argument));
    }
    argument
}

/// The witness inside all of the bindings.
pub fn bound_witness(
    relations: &Relations,
    scope: &Scope<'_>,
    home: Home<'_>,
    ty: Ty,
    instance: &Instance,
) -> Ty
    requires reads { CanRead scope.now home ty }
    requires fits { Fits instance.now home ty }
    requires supplies { Supplies relations.now.tables instance.now home ty }
    requires witness {
        EndsInWitness (world relations.now.tables) home.table.now home.generics.now ty
    }
    ensures reads { CanRead scope.now home result }
    ensures fits { Fits instance.now home result }
    ensures supplies { Supplies relations.now.tables instance.now home result }
    ensures witness { IsSome (shown_in relations.now.tables home result) }
    ensures inside { EndsAt home.table.now result ty }
{
    let mut value = ty;
    'inward: while let Head::Binding(_) = scope.head(home, value) {
        value = homes::parts(home, value, instance)[0];
    }
    value
}

/// The argument for `ty`, from the evidence for its [`bound_witness`].
pub fn bind_witness(
    relations: &mut Relations,
    scope: &Scope<'_>,
    home: Home<'_>,
    ty: Ty,
    evidence: EvidenceId,
) -> Argument
    requires reads { CanRead scope.now home ty }
    requires evidence { HasEvidence relations.old.tables evidence }
    requires shows { ShowsInside relations.old.tables evidence home ty }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IsArgument relations.new.tables result }
    ensures role {
        Witnesses
          (world relations.new.tables)
          relations.new.tables.rows home.table.now home.generics.now ty
          (role_in relations.new.tables result)
    }
    ensures shown { assumed_in result ≡ None }
{
    let Head::Binding(index) = scope.head(home, ty) else {
        return Argument::Witness(evidence);
    };
    let last = innermost(scope, home, ty, index, true);
    let inner = Argument::FixedWitness(last.index, evidence);
    wrap(relations, last.supertraits, inner)
}
