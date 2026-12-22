// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Takes the locals that a fact mentions out of the table of those that no fact names.

ghost { from Rattle.mir.specs.Meaning use operand_of };
ghost {
  from Rattle.mir_optimizer.specs.Propagating.Facts use
    Avoids, Has, HasEach, HasNames, Narrows, other_than
};
ghost { from Rattle.mir_optimizer.specs.Promote.Reading use step_operands };
ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use IsAllowed, StepsName, below };
ghost { from RattleLanguage.Proofs.Options use All };
ghost { from std.List use map };

use super::facts::Fact;
use crate::table::Table;
use mir::{List, Operand, Projection};

#[inline]
pub fn name_in_fact(unnamed: &mut Table<bool>, fact: &Fact)
    requires { HasNames (length unnamed.old) fact.now }
    ensures { Narrows unnamed.old unnamed.new λ x. Avoids x fact.now }
{
    match fact {
        Fact::Unknown | Fact::Storage(_) | Fact::Numbers(_) | Fact::Lanes(_) => {}
        Fact::Value(value) => name(unnamed, *value),
        Fact::AddressOf(place) => {
            name(unnamed, place.pointer);
            name_in_steps(unnamed, List::new(place.steps.as_slice()));
        }
        Fact::Construct(_, fields) => name_each(unnamed, List::new(fields.as_slice())),
        Fact::Addr(pointer) => name(unnamed, Operand::Copy(*pointer)),
        Fact::Scaled(count, ..) => name(unnamed, *count),
        Fact::Further(pointer, count, ..) => {
            name(unnamed, Operand::Copy(*pointer));
            name(unnamed, *count);
        }
    }
}

fn name_each(unnamed: &mut Table<bool>, mut operands: List<'_, Operand>)
    requires { HasEach (length unnamed.old) operands }
    ensures {
        Narrows unnamed.old unnamed.new
          λ x. All (IsAllowed (other_than x)) (map operand_of operands)
    }
{
    'operands: while let Some(operand) = operands.next() {
        name(unnamed, operand);
    }
}

fn name_in_steps(unnamed: &mut Table<bool>, mut steps: List<'_, Projection>)
    requires { StepsName (below (length unnamed.old)) steps }
    ensures { Narrows unnamed.old unnamed.new λ x. StepsName (other_than x) steps }
{
    'steps: while let Some(step) = steps.next() {
        name_in_step(unnamed, step);
    }
}

#[inline]
fn name_in_step(unnamed: &mut Table<bool>, step: Projection)
    requires { All (IsAllowed (below (length unnamed.old))) (step_operands step) }
    ensures {
        Narrows unnamed.old unnamed.new λ x. All (IsAllowed (other_than x)) (step_operands step)
    }
{
    match step {
        Projection::Element(index) => name(unnamed, index),
        Projection::Further(count) => name(unnamed, count),
        Projection::Field(..) => {}
        Projection::Unaligned => {}
    }
}

#[inline]
fn name(unnamed: &mut Table<bool>, operand: Operand)
    requires { Has (length unnamed.old) operand }
    ensures { Narrows unnamed.old unnamed.new λ x. IsAllowed (other_than x) (operand_of operand) }
{
    match operand {
        Operand::Copy(local) => unnamed.put(local, false),
        Operand::Constant(..) => {}
        Operand::WideConstant(..) => {}
    }
}
