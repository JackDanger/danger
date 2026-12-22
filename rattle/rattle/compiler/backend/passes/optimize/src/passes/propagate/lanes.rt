// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Follows the lanes of vectors of known numbers, and turns a shuffle whose indices are known into
//! one that names them.

ghost { from Rattle.mir.specs.Meaning use operand_of, rvalue_of, ty_of, vector_op_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Propagating use PropagatorIn };
ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use StatementIn, StaysTyped };
ghost { from Rattle.mir_optimizer.specs.Propagating.Facts use Has, facts_of };
ghost { from Rattle.mir_optimizer.specs.Propagating.Folding use word_width };
ghost {
  from Rattle.mir_optimizer.specs.Propagating.Knowledge use
    AreIndices, AreIndicesIn, FillsWith, FoldsIn, FoldsInLanes, IsBuiltOf, IsIn, IsSized, room, seen
};
ghost {
  from Rattle.mir_optimizer.specs.Propagating.Propagation use
    IsReady, KeepsScope, NotesOf, Steps, state
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use IsAllowed, NamesOnly, below };
ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use StaysTame };
ghost { from Rattle.mir_optimizer.specs.Terms use IsTypeBelow, Knows, count_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use IsLanewise, Wrote };
ghost { from RattleLanguage.Proofs.Options use All };
ghost { from RattleLanguage.Syntax use from_array, shuffle_by, skip, vector, ◌⨾◌ };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleMirOptimizer.Operands use EachBy };
ghost { from RattleMirOptimizer.Promote.Reads use operands_of, vector_operands };
ghost { from RattleMirOptimizer.Propagate use IsNumber, is_whole };
ghost { from std.List use map };

use super::Propagator;
use super::facts::{Fact, Facts};
use super::rvalues::Knowledge;
use crate::mapping::map_leaf;
use crate::passes::common::extend;
use crate::passes::fold::Integer;
use crate::table::Table;
use crate::terms::{Terms, lanes_of};
use crate::writer::Writer;
use mir::{List, Local, Operand, Rvalue, Statement, Ty, VectorOp};

impl Propagator {
    pub(super) fn from_array(&mut self, target: Local, array: Operand, out: &mut Writer) -> bool
        requires ready { IsReady self.old }
        requires names {
            NamesOnly
              (below (room self.old.knowledge))
              (vector target (from_array (operand_of array)))
        }
        ensures learns {
            (terms : _)
            → Wrote out.old out.new (
                Steps
                  (state self.old terms)
                  (state self.new terms)
                  result
                  (vector target (from_array (operand_of array)) ⨾ skip))
        }
        ensures scope { KeepsScope self.old self.new out.old out.new }
        ensures tame { StaysTame out.old out.new (length self.old.is_exited) }
        ensures notes {
            NotesOf self.old self.new (vector target (from_array (operand_of array)) ⨾ skip)
        }
        ensures typed {
            (count : ℕ)
            → PropagatorIn count self.old
              × StatementIn count (vector target (from_array (operand_of array)))
            → PropagatorIn count self.new × StaysTyped out.old out.new count
        }
    {
        let source = self.knowledge.value(array);
        let Some(numbers) = numbers_in(&self.knowledge.facts, source) else {
            return self.leaf(Statement::Vector(target, VectorOp::FromArray(array)), out);
        };
        out.push(&Statement::Vector(target, VectorOp::FromArray(source)));
        self.record(target, Fact::Numbers(numbers));
        true
    }

    pub(super) fn shuffle_by(
        &mut self,
        target: Local,
        first: Operand,
        second: Operand,
        indices: Operand,
        out: &mut Writer,
    ) -> bool
        requires ready { IsReady self.old }
        requires names {
            NamesOnly (below (room self.old.knowledge)) (
              vector target
                (shuffle_by (operand_of first) (operand_of second) (operand_of indices)))
        }
        ensures learns {
            (terms : _)
            → Wrote out.old out.new (
                Steps (state self.old terms) (state self.new terms) result (
                  vector target
                    (shuffle_by (operand_of first) (operand_of second) (operand_of indices))
                  ⨾ skip))
        }
        ensures scope { KeepsScope self.old self.new out.old out.new }
        ensures tame { StaysTame out.old out.new (length self.old.is_exited) }
        ensures notes {
            NotesOf self.old self.new (
              vector target (shuffle_by (operand_of first) (operand_of second) (operand_of indices))
              ⨾ skip)
        }
        ensures typed {
            (count : ℕ)
            → PropagatorIn count self.old
              × StatementIn count (
                  vector target
                    (shuffle_by (operand_of first) (operand_of second) (operand_of indices)))
            → PropagatorIn count self.new × StaysTyped out.old out.new count
        }
    {
        let low = self.knowledge.value(first);
        let high = self.knowledge.value(second);
        let known = self.knowledge.value(indices);
        let Some(numbers) = indices_in(&self.knowledge.facts, known) else {
            let shuffle = VectorOp::ShuffleBy(first, second, indices);
            return self.leaf(Statement::Vector(target, shuffle), out);
        };
        let shuffle = VectorOp::Shuffle(low, high, List::new(numbers.as_slice()));
        out.push(&Statement::Vector(target, shuffle));
        self.record(target, Fact::Unknown);
        true
    }

    pub(super) fn lanewise(
        &mut self,
        target: Local,
        operation: VectorOp<'_>,
        terms: &Terms<'_>,
        out: &mut Writer,
    ) -> bool
        requires ready { IsReady self.old }
        requires names {
            NamesOnly (below (room self.old.knowledge)) (vector target (vector_op_of operation))
        }
        requires tame { IsLanewise (vector_op_of operation) }
        requires typed { PropagatorIn (count_of terms.now) self.old }
        ensures learns {
            Wrote out.old out.new (
              Steps
                (state self.old terms.now)
                (state self.new terms.now)
                result
                (vector target (vector_op_of operation) ⨾ skip))
        }
        ensures scope { KeepsScope self.old self.new out.old out.new }
        ensures tame { StaysTame out.old out.new (length self.old.is_exited) }
        ensures notes {
            NotesOf self.old self.new (vector target (vector_op_of operation) ⨾ skip)
        }
        ensures typed {
            (count : ℕ)
            → PropagatorIn count self.old
              × StatementIn count (vector target (vector_op_of operation))
            → PropagatorIn count self.new × StaysTyped out.old out.new count
        }
    {
        let ty = self.knowledge.types.item(target);
        let Some(lanes) = lanes_given(&self.knowledge, &operation, ty, terms) else {
            return self.leaf(Statement::Vector(target, operation), out);
        };
        map_leaf(
            Statement::Vector(target, operation),
            &mut self.knowledge,
            out,
        );
        self.record(target, Fact::Lanes(lanes));
        true
    }
}

/// What the operation puts in each lane of a vector of this type.
fn lanes_given(
    known: &Knowledge,
    operation: &VectorOp<'_>,
    ty: Ty,
    terms: &Terms<'_>,
) -> Option<Table<Operand>>
    requires sized { IsSized known.now }
    requires names {
        All (IsAllowed (below (room known.now))) (vector_operands (vector_op_of operation.now))
    }
    requires typed { IsTypeBelow (count_of terms.now) ty }
    ensures {
        Knows terms.now λ c.
          word_width c ≡ 64
          → IfSome result (FillsWith c (seen known.now) (vector_op_of operation.now) (ty_of ty))
    }
{
    let (lane, count) = lanes_of(terms, ty)?;
    if !is_whole(lane) || count > MOST_LANES {
        return None;
    }
    match operation {
        VectorOp::LaneIndices => Some(counted(lane, count)),
        VectorOp::EachLane(rvalue) => folded(known, rvalue, count),
        _ => None,
    }
}

fn folded(known: &Knowledge, rvalue: &Rvalue<'_>, count: u32) -> Option<Table<Operand>>
    requires sized { IsSized known.now }
    requires names { All (IsAllowed (below (room known.now))) (operands_of (rvalue_of rvalue.now)) }
    ensures {
        IfSome result
          λ it. (length it ≡ count) × FoldsInLanes (seen known.now) (rvalue_of rvalue.now) it
    }
{
    let mut lanes = Table::new();
    for lane in 0..count {
        lanes.push(folded_in(known, rvalue, lane)?);
    }
    Some(lanes)
}

fn folded_in(known: &Knowledge, rvalue: &Rvalue<'_>, lane: u32) -> Option<Operand>
    requires sized { IsSized known.now }
    requires names { All (IsAllowed (below (room known.now))) (operands_of (rvalue_of rvalue.now)) }
    ensures { IfSome result (FoldsIn (seen known.now) (rvalue_of rvalue.now) lane) }
{
    match rvalue {
        Rvalue::Operand(a) => in_lane(known, *a, lane),
        Rvalue::Binary(op, ty, a, b) => {
            let (left, right) = (in_lane(known, *a, lane)?, in_lane(known, *b, lane)?);
            Integer::of(*ty)?.binary(*op, left, right)
        }
        Rvalue::TruncatingCast(from, to, a) => {
            let (source, target) = (Integer::of(*from)?, Integer::of(*to)?);
            source.cast(target, in_lane(known, *a, lane)?)
        }
        _ => None,
    }
}

fn in_lane(known: &Knowledge, operand: Operand, lane: u32) -> Option<Operand>
    requires sized { IsSized known.now }
    requires names { Has (room known.now) operand }
    ensures { IfSome result λ it. IsIn (seen known.now) lane (operand_of operand) (operand_of it) }
{
    let value = known.value(operand);
    if let Operand::Constant(..) = value {
        return Some(value);
    }
    known.facts.lanes(value)?.try_get(lane)
}

/// No shuffle names a later lane.
const MOST_LANES: u32 = 128;

fn counted(lane: Ty, count: u32) -> Table<Operand>
    requires { count ≤ 128 }
    ensures { (length result ≡ count) × AreIndices (ty_of lane) result }
{
    let mut lanes = Table::new();
    for index in 0..count {
        lanes.push(Operand::Constant(lane, index as u64));
    }
    lanes
}

fn indices_in(facts: &Facts, indices: Operand) -> Option<Table<u32>>
    requires { Has facts.now.count indices }
    ensures { IfSome result (AreIndicesIn (facts_of facts.now.events) (operand_of indices)) }
{
    if let Some(lanes) = facts.lanes(indices) {
        return numbers_of(List::new(lanes.as_slice()));
    }
    let mut numbers = Table::new();
    extend(&mut numbers, facts.numbers(indices)?, 0);
    Some(numbers)
}

/// The numbers that an array was built of.
fn numbers_in(facts: &Facts, array: Operand) -> Option<Table<u32>>
    requires { Has facts.now.count array }
    ensures { IfSome result (IsBuiltOf (facts_of facts.now.events) (operand_of array)) }
{
    let Operand::Copy(local) = array else {
        return None;
    };
    numbers_of(facts.built(local)?.1)
}

fn numbers_of(mut operands: List<'_, Operand>) -> Option<Table<u32>>
    ensures { IfSome result (EachBy IsNumber (map operand_of operands)) }
{
    let mut numbers = Table::new();
    'operands: while let Some(operand) = operands.next() {
        numbers.push(number_of(operand)?);
    }
    Some(numbers)
}

fn number_of(operand: Operand) -> Option<u32>
    ensures { IfSome result (IsNumber (operand_of operand)) }
{
    let Operand::Constant(ty, bits) = operand else {
        return None;
    };
    if is_whole(ty) & (bits < 128) {
        Some(bits as u32)
    } else {
        None
    }
}

fn is_whole(ty: Ty) -> bool
    ensures { result ≡ is_whole (ty_of ty) }
{
    matches!(ty, Ty::Int(_) | Ty::Usize | Ty::Isize)
}
