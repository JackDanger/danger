// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The instances that a function pointer or a `dyn` leads to.

ghost { from Rattle.mir.specs.Meaning use function_ref_of, rvalue_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use CalleeIn, RvalueIn };
ghost { from Rattle.mir_optimizer.specs.Waves.Calls use IsResolved };
ghost {
  from Rattle.mir_optimizer.specs.Terms use
    AreBelow, AreInstancesBelow, KeepsItems, Learns, StaysAccepting, count_of
};
ghost { from Rattle.mir_optimizer.types use terms-node-Instance as Instance };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use super::evaluate::each_known;
use super::{Environment, Head, Instance, TermId, Terms};
use crate::table::try_u32;
use base::{ItemId, SmallVec};
use limits::MAX_EXPOSED_WITNESSES;
use mir::{FunctionRef, Rvalue};

/// A method that has generic parameters of its own lacks those arguments.
pub fn exposed_by(
    terms: &mut Terms<'_>,
    pointer: &Rvalue<'_>,
    environment: &Environment,
) -> Vec<Instance>
    requires closed { AreBelow (count_of terms.old) environment.now }
    requires typed { RvalueIn (length environment.now) (rvalue_of pointer.now) }
    ensures learns { Learns terms.old terms.new λ _. ⊤ }
    ensures items { KeepsItems terms.old terms.new }
    ensures accepting { StaysAccepting terms.old terms.new }
    ensures has { AreInstancesBelow (count_of terms.new) result }
    ensures resolved { All (IsResolved terms.new) result }
{
    let mut instances = Vec::new();
    match pointer {
        Rvalue::FunctionPointer(callee) => {
            add_instance(terms.callee(callee, environment), &mut instances)
        }
        Rvalue::TablePointer(index) => add_dyn(terms, environment.item(*index), &mut instances),
        _ => {}
    }
    instances
}

/// Those arguments, which a call through the `dyn` gives.
pub fn handed_by(callee: &FunctionRef<'_>, environment: &Environment) -> Option<SmallVec<TermId>>
    requires { CalleeIn (length environment.now) (function_ref_of callee.now) }
    ensures { (limit : ℕ) → AreBelow limit environment.now → IfSome result (AreBelow limit) }
{
    match callee {
        FunctionRef::Method(_, _, _, own) => each_known(own.clone(), environment),
        _ => None,
    }
}

/// A `dyn` also has the methods of its witness's parts, such as its supertraits'. Only shared code
/// gets to their parts in turn, which need not end.
fn add_dyn(terms: &mut Terms<'_>, witness: TermId, out: &mut Vec<Instance>)
    requires witness { witness < count_of terms.old }
    requires earlier { AreInstancesBelow (count_of terms.old) out.old }
    requires resolved { All (IsResolved terms.old) out.old }
    ensures learns { Learns terms.old terms.new λ _. ⊤ }
    ensures items { KeepsItems terms.old terms.new }
    ensures accepting { StaysAccepting terms.old terms.new }
    ensures has { AreInstancesBelow (count_of terms.new) out.new }
    ensures resolved { All (IsResolved terms.new) out.new }
{
    let mut witnesses = Vec::new();
    witnesses.push(witness);
    add_members(terms, 0, usize::MAX, &mut witnesses, out);

    let most = witnesses
        .len()
        .saturating_add(MAX_EXPOSED_WITNESSES as usize);
    let mut position = 1;
    while position < witnesses.len() {
        add_members(terms, position, most, &mut witnesses, out);
        position += 1;
    }
}

/// Lists the witness's parts too, until the list is `most` long.
fn add_members(
    terms: &mut Terms<'_>,
    position: usize,
    most: usize,
    witnesses: &mut Vec<TermId>,
    out: &mut Vec<Instance>,
) -> Option<()>
    requires witnesses { AreBelow (count_of terms.old) witnesses.old }
    requires earlier { AreInstancesBelow (count_of terms.old) out.old }
    requires resolved { All (IsResolved terms.old) out.old }
    ensures learns { Learns terms.old terms.new λ _. ⊤ }
    ensures items { KeepsItems terms.old terms.new }
    ensures accepting { StaysAccepting terms.old terms.new }
    ensures witnesses { AreBelow (count_of terms.new) witnesses.new }
    ensures has { AreInstancesBelow (count_of terms.new) out.new }
    ensures resolved { All (IsResolved terms.new) out.new }
{
    let witness = *witnesses.as_slice().get(position)?;
    let (trait_id, parts, methods) = outline(terms, witness)?;
    'methods: for index in 0..methods {
        add_instance(method(terms, witness, trait_id, index), out);
    }
    let depth = terms.max_type_depth();
    'parts: for index in 0..parts {
        if witnesses.len() >= most {
            break;
        }
        let part = terms.part(witness, index, depth);
        add_witness(terms, part, witnesses);
    }
    Some(())
}

/// A witness's trait, and how many parts and methods it has.
fn outline(terms: &Terms<'_>, witness: TermId) -> Option<(ItemId, u32, u32)>
    requires { witness < count_of terms.now }
{
    let found = terms.implementation(terms.head(witness))?;
    Some((
        found.trait_id,
        try_u32(found.parts.len())?,
        try_u32(found.methods.len())?,
    ))
}

fn method(terms: &mut Terms<'_>, witness: TermId, trait_id: ItemId, index: u32) -> Option<Instance>
    requires { witness < count_of terms.old }
    ensures learns { Learns terms.old terms.new λ _. ⊤ }
    ensures items { KeepsItems terms.old terms.new }
    ensures accepting { StaysAccepting terms.old terms.new }
    ensures has { IfSome result λ it. it.term < count_of terms.new }
    ensures resolved { IfSome result (IsResolved terms.new) }
{
    let (function, arguments) = terms.method(witness, trait_id, index)?;
    let term = terms.intern(Head::Applied(function), arguments.as_slice());
    Some(Instance { function, term })
}

fn add_instance<level l>(found: Option<Instance>, out: &mut Vec<Instance>)
where
    l >= 1,
    logic l
    ensures { (P : Instance → Type 0) → IfSome found P → All P out.old → All P out.new }
{
    if let Some(instance) = found {
        out.push(instance);
    }
}

/// Leaves out a type, and a witness that is already there.
fn add_witness(terms: &Terms<'_>, part: Option<TermId>, out: &mut Vec<TermId>)
    requires part { IfSome part λ it. it < count_of terms.now }
    requires earlier { AreBelow (count_of terms.now) out.old }
    ensures { AreBelow (count_of terms.now) out.new }
{
    if let Some(term) = part
        && matches!(terms.head(term), Head::Applied(_))
        && !out.as_slice().contains(&term)
    {
        out.push(term);
    }
}
