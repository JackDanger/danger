// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The test that a body uses only the variables that are in scope, and the exits that have targets.
//!
//! Each variable has a mark, which is set while the variable is in scope. The walk comes to every
//! statement, so it also tests what lowering needs of each.

ghost {
  from Rattle.body.specs.Internal.Covering use Fits, HoldsIn, HoldsInTask, HoldsInside, IsFor
};
ghost { from Rattle.body.specs.Internal.Readers use FollowInside, Follows };
ghost {
  from Rattle.body.specs.Internal.Scoping use
    Accepts, Declares, IsAhead, IsMarked, IsTask, Owes, Passes, PassesBody, PassesInside,
    PassesScope, SeesInside, SeesScope, declared, holds_bodies, parameter_marks, unmarked
};
ghost {
  from Rattle.body.specs.Ranges use
    CanEnter, CanStart, HasCallee, HasPlace, NoteIn, OperandIn, RvalueIn, StatementIn,
    targets_needed, variables_of
};
ghost { from Rattle.body.specs.Types.RangedStructureLowering use Lowering };
ghost {
  from Rattle.body.specs.Typing use
    IsScoped, in_callee, in_note, in_operand, in_rvalue, named_by, on_path
};
ghost { from Rattle.body.types use ranged-scopes-Task as Task, statement-Statement as Statement };
ghost { from Rattle.types.specs.Checks.Kinds use World };
ghost { from RattleLemmas.Lists use flat_map };
ghost { from RattleLemmas.Options use IfSome, IsSomeAnd };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use super::structure::Lowering;
use crate::function::Node;
use crate::{
    Arm, Await, Body, Callee, CalleeId, Note, Operand, Operands, Place, Point, Ranged, Rvalue,
    Statement, Step, Variable, Variables,
};

/// What is left to do, with the next one last.
#[derive(Clone, Copy)]
enum Task {
    /// With the number of blocks and loops around it.
    Walk(Body, u64),
    Leave(Variables),
}

const LIKELY_TASKS: usize = 16;

/// `lowering` is for a body that is to be lowered.
pub fn is_nested(ranged: Ranged<'_>, lowering: Option<Lowering<'_>>) -> bool
    requires { IsFor ranged.function.now lowering }
    ensures exits { IsTrue result → CanStart ranged.function.now }
    ensures scopes { IsTrue result → (world : World) → IsScoped world ranged.function.now }
    ensures fits {
        IsTrue result → All (Fits lowering) ranged.function.now.tables.nodes
    }
    ensures passes {
        (world : World)
        → CanStart ranged.function.now
        → IsScoped world ranged.function.now
        → All (Fits lowering) ranged.function.now.tables.nodes
        → IsTrue result
    }
{
    let (mut parameters, mut tasks) = (mark_parameters(ranged), Vec::with_capacity(LIKELY_TASKS));
    let marks = parameters.as_mut_slice();
    add_body(ranged, marks, 0, ranged.on_cancel(), &mut tasks);
    add_body(ranged, marks, 0, ranged.body(), &mut tasks);
    finishes(ranged, lowering, marks, &mut tasks)
}

fn mark_parameters(ranged: Ranged<'_>) -> Vec<bool>
    ensures { result ≡ parameter_marks ranged.function.now }
{
    let mut marks = Vec::with_capacity(ranged.variable_count() as usize);
    marks.resize(ranged.parameter_count() as usize, true);
    marks.resize(ranged.variable_count() as usize, false);
    marks
}

// Bodies

fn finishes(
    ranged: Ranged<'_>,
    lowering: Option<Lowering<'_>>,
    marks: &mut [bool],
    tasks: &mut Vec<Task>,
) -> bool
    requires same { IsFor ranged.function.now lowering }
    requires count { length marks.old ≡ variables_of ranged.function.now }
    requires tasks { All (IsTask ranged.function.now) tasks.old }
    ensures owes { IsTrue result → Owes ranged.function.now marks.old tasks.old }
    ensures fits {
        IsTrue result
        → All (HoldsInTask ranged.function.now (Fits lowering)) tasks.old
    }
    ensures passes {
        All (Fits lowering) ranged.function.now.tables.nodes
        → Accepts ranged.function.now marks.old tasks.old
        → IsTrue result
    }
{
    while let Some(task) = tasks.pop() {
        match task {
            Task::Walk(body, targets) => {
                if !walks(ranged, lowering, marks, targets, body, tasks) {
                    return false;
                }
            }
            Task::Leave(variables) => unmark(marks, ranged.variables(variables)),
        }
    }
    true
}

/// It goes into the first body of a statement that holds any, and leaves the rest as tasks.
#[inline]
fn walks(
    ranged: Ranged<'_>,
    lowering: Option<Lowering<'_>>,
    marks: &mut [bool],
    targets: u64,
    body: Body,
    tasks: &mut Vec<Task>,
) -> bool
    requires same { IsFor ranged.function.now lowering }
    requires count { length marks.old ≡ variables_of ranged.function.now }
    requires tasks { All (IsTask ranged.function.now) tasks.old }
    requires ahead { IsAhead ranged.function.now targets body }
    ensures count { length marks.new ≡ length marks.old }
    ensures tasks { All (IsTask ranged.function.now) tasks.new }
    ensures walks {
        IsTrue result
        → Owes ranged.function.now marks.new tasks.new
        → Passes ranged.function.now marks.old targets body
          × Owes ranged.function.now marks.old tasks.old
    }
    ensures fits {
        IsTrue result
        → All (HoldsInTask ranged.function.now (Fits lowering)) tasks.new
        → HoldsIn ranged.function.now (Fits lowering) body.field-0
          × All (HoldsInTask ranged.function.now (Fits lowering)) tasks.old
    }
    ensures passes {
        All (Fits lowering) ranged.function.now.tables.nodes
        → PassesBody ranged.function.now marks.old targets body
        → Accepts ranged.function.now marks.old tasks.old
        → IsTrue result × Accepts ranged.function.now marks.new tasks.new
    }
{
    let mut next = (body, targets);
    while next.0.0.start != next.0.0.end {
        let Some(after) = passes_first(ranged, lowering, marks, next.1, next.0, tasks) else {
            return false;
        };
        next = after;
    }
    true
}

/// Tests a body's first statement, and gives what to walk next.
#[inline(always)]
fn passes_first(
    ranged: Ranged<'_>,
    lowering: Option<Lowering<'_>>,
    marks: &mut [bool],
    targets: u64,
    body: Body,
    tasks: &mut Vec<Task>,
) -> Option<(Body, u64)>
    requires same { IsFor ranged.function.now lowering }
    requires count { length marks.old ≡ variables_of ranged.function.now }
    requires tasks { All (IsTask ranged.function.now) tasks.old }
    requires ahead { IsAhead ranged.function.now targets body }
    requires left { ¬ (body.field-0.start ≡ body.field-0.end) }
    ensures count { length marks.new ≡ length marks.old }
    ensures tasks { All (IsTask ranged.function.now) tasks.new }
    ensures ahead { IfSome result λ next. IsAhead ranged.function.now next.1 next.0 }
    ensures walks {
        IfSome result λ next.
          Passes ranged.function.now marks.new next.1 next.0
          → Owes ranged.function.now marks.new tasks.new
          → Passes ranged.function.now marks.old targets body
            × Owes ranged.function.now marks.old tasks.old
    }
    ensures fits {
        IfSome result λ next.
          HoldsIn ranged.function.now (Fits lowering) next.0.field-0
          → All (HoldsInTask ranged.function.now (Fits lowering)) tasks.new
          → HoldsIn ranged.function.now (Fits lowering) body.field-0
            × All (HoldsInTask ranged.function.now (Fits lowering)) tasks.old
    }
    ensures passes {
        All (Fits lowering) ranged.function.now.tables.nodes
        → PassesBody ranged.function.now marks.old targets body
        → Accepts ranged.function.now marks.old tasks.old
        → IsSomeAnd result λ next.
          PassesBody ranged.function.now marks.new next.1 next.0
          × Accepts ranged.function.now marks.new tasks.new
    }
{
    let node = ranged.node(Point(body.0.start));
    if !sees_named(ranged, marks, &node.statement) {
        return None;
    }
    if !fits(ranged, lowering, node) {
        return None;
    }
    let rest = body.rest_from(node.end);
    if holds_bodies(&node.statement) {
        add_body(ranged, marks, targets, rest, tasks);
        return enter(ranged, marks, targets, &node.statement, tasks);
    }
    if has_target(ranged, targets, &node.statement) {
        Some((rest, targets))
    } else {
        None
    }
}

#[inline(always)]
fn fits(ranged: Ranged<'_>, lowering: Option<Lowering<'_>>, node: &Node) -> bool
    requires same { IsFor ranged.function.now lowering }
    requires has { StatementIn ranged.function.now node.now.statement }
    ensures { IsTrue result ↔ Fits lowering node.now }
{
    match lowering {
        Some(it) => it.fits(node),
        None => true,
    }
}

#[inline(always)]
fn holds_bodies(statement: &Statement) -> bool
    ensures { result ≡ holds_bodies statement.now }
{
    matches!(
        *statement,
        Statement::Scope(..)
            | Statement::Branch(..)
            | Statement::Switch(..)
            | Statement::Block(_)
            | Statement::Loop(_)
            | Statement::Await(..)
    )
}

#[inline(always)]
fn has_target(ranged: Ranged<'_>, targets: u64, statement: &Statement) -> bool
    requires { holds_bodies statement.now ≡ false }
    ensures enters { IsTrue result → CanEnter ranged.function.now targets statement.now }
    ensures passes { targets_needed statement.now ≤ targets → IsTrue result }
{
    match *statement {
        Statement::Exit(depth) => (depth as u64) < targets,
        _ => true,
    }
}

#[inline(always)]
fn sees_named(ranged: Ranged<'_>, marks: &[bool], statement: &Statement) -> bool
    requires count { length marks.now ≡ variables_of ranged.function.now }
    requires has { StatementIn ranged.function.now statement.now }
    ensures {
        (world : World)
        → IsTrue result
          ↔ All (IsMarked marks.now) (named_by world ranged.function.now statement.now)
    }
{
    match *statement {
        Statement::Assign(variable, value) => {
            is_marked(marks, variable) && sees_rvalue(ranged, marks, value)
        }
        Statement::Call(variable, callee, operands) => {
            sees_call(ranged, marks, variable, callee, operands)
        }
        Statement::Write(place, value) | Statement::Replace(place, value, _) => {
            sees_write(ranged, marks, place, value)
        }
        Statement::Unpack(place, _) | Statement::Drop(place, _) | Statement::Switch(place, ..) => {
            sees_place(ranged, marks, place)
        }
        Statement::Return(value) | Statement::Branch(value, ..) => {
            sees_operand(ranged, marks, value)
        }
        Statement::Note(note) => sees_note(ranged, marks, note),
        Statement::Await(it, body) => sees_await(ranged, marks, it, body),
        _ => true,
    }
}

/// Gives the body to walk first.
#[inline(always)]
fn enter(
    ranged: Ranged<'_>,
    marks: &mut [bool],
    targets: u64,
    statement: &Statement,
    tasks: &mut Vec<Task>,
) -> Option<(Body, u64)>
    requires count { length marks.old ≡ variables_of ranged.function.now }
    requires tasks { All (IsTask ranged.function.now) tasks.old }
    requires has { StatementIn ranged.function.now statement.now }
    requires holds { IsTrue (holds_bodies statement.now) }
    requires few { FollowInside ranged.function.now (record { field-0 = targets }) statement.now }
    ensures count { length marks.new ≡ length marks.old }
    ensures tasks { All (IsTask ranged.function.now) tasks.new }
    ensures ahead { IfSome result λ next. IsAhead ranged.function.now next.1 next.0 }
    ensures enters {
        IfSome result λ next.
          Passes ranged.function.now marks.new next.1 next.0
          → Owes ranged.function.now marks.new tasks.new
          → CanEnter ranged.function.now targets statement.now
            × SeesInside ranged.function.now marks.old statement.now
            × Owes ranged.function.now marks.old tasks.old
    }
    ensures covers {
        IfSome result λ next. (lowering : Option Lowering)
          → HoldsIn ranged.function.now (Fits lowering) next.0.field-0
          → All (HoldsInTask ranged.function.now (Fits lowering)) tasks.new
          → HoldsInside ranged.function.now (Fits lowering) statement.now
            × All (HoldsInTask ranged.function.now (Fits lowering)) tasks.old
    }
    ensures passes {
        PassesInside ranged.function.now marks.old targets statement.now
        → Accepts ranged.function.now marks.old tasks.old
        → IsSomeAnd result λ next.
          PassesBody ranged.function.now marks.new next.1 next.0
          × Accepts ranged.function.now marks.new tasks.new
    }
{
    match *statement {
        Statement::Scope(variables, body) => {
            if opens_scope(ranged, marks, targets, variables, body, tasks) {
                Some((body, targets))
            } else {
                None
            }
        }
        Statement::Branch(_, on_true, on_false) => {
            add_body(ranged, marks, targets, on_false, tasks);
            Some((on_true, targets))
        }
        Statement::Switch(_, arms, otherwise) => {
            add_arms(ranged, marks, targets, ranged.arms(arms), tasks);
            Some((otherwise, targets))
        }
        Statement::Block(body) | Statement::Loop(body) => Some((body, targets + 1)),
        Statement::Await(_, body) => Some((body, targets)),
        _ => unreachable!(),
    }
}

#[inline(always)]
fn opens_scope(
    ranged: Ranged<'_>,
    marks: &mut [bool],
    targets: u64,
    variables: Variables,
    body: Body,
    tasks: &mut Vec<Task>,
) -> bool
    requires count { length marks.old ≡ variables_of ranged.function.now }
    requires tasks { All (IsTask ranged.function.now) tasks.old }
    requires has { IsTask ranged.function.now (Task.Leave variables) }
    ensures count { length marks.new ≡ length marks.old }
    ensures tasks { All (IsTask ranged.function.now) tasks.new }
    ensures enters {
        IsTrue result
        → Passes ranged.function.now marks.new targets body
        → Owes ranged.function.now marks.new tasks.new
        → SeesScope ranged.function.now marks.old
            (declared ranged.function.now variables)
            body
          × Owes ranged.function.now marks.old tasks.old
    }
    ensures covers {
        (lowering : Option Lowering)
        → All (HoldsInTask ranged.function.now (Fits lowering)) tasks.new
        → All (HoldsInTask ranged.function.now (Fits lowering)) tasks.old
    }
    ensures passes {
        PassesScope ranged.function.now marks.old targets
          (declared ranged.function.now variables)
          body
        → Accepts ranged.function.now marks.old tasks.old
        → IsTrue result
          × PassesBody ranged.function.now marks.new targets body
          × Accepts ranged.function.now marks.new tasks.new
    }
{
    if !declare(marks, ranged.variables(variables)) {
        return false;
    }
    tasks.push(Task::Leave(variables));
    true
}

/// An empty body has nothing to test.
#[inline(always)]
fn add_body(ranged: Ranged<'_>, marks: &[bool], targets: u64, body: Body, tasks: &mut Vec<Task>)
    requires tasks { All (IsTask ranged.function.now) tasks.old }
    requires ahead { IsAhead ranged.function.now targets body }
    ensures tasks { All (IsTask ranged.function.now) tasks.new }
    ensures adds {
        Owes ranged.function.now marks.now tasks.new
        → Passes ranged.function.now marks.now targets body
          × Owes ranged.function.now marks.now tasks.old
    }
    ensures covers {
        (lowering : Option Lowering)
        → All (HoldsInTask ranged.function.now (Fits lowering)) tasks.new
        → HoldsIn ranged.function.now (Fits lowering) body.field-0
          × All (HoldsInTask ranged.function.now (Fits lowering)) tasks.old
    }
    ensures passes {
        PassesBody ranged.function.now marks.now targets body
        → Accepts ranged.function.now marks.now tasks.old
        → Accepts ranged.function.now marks.now tasks.new
    }
{
    if body.0.start != body.0.end {
        tasks.push(Task::Walk(body, targets));
    }
}

fn add_arms(ranged: Ranged<'_>, marks: &[bool], targets: u64, arms: &[Arm], tasks: &mut Vec<Task>)
    requires tasks { All (IsTask ranged.function.now) tasks.old }
    requires few {
        All (λ arm. Follows ranged.function.now (record { field-0 = targets }) arm.body) arms.now
    }
    ensures tasks { All (IsTask ranged.function.now) tasks.new }
    ensures adds {
        Owes ranged.function.now marks.now tasks.new
        → All (λ arm. Passes ranged.function.now marks.now targets arm.body) arms.now
          × Owes ranged.function.now marks.now tasks.old
    }
    ensures covers {
        (lowering : Option Lowering)
        → All (HoldsInTask ranged.function.now (Fits lowering)) tasks.new
        → All (λ arm. HoldsIn ranged.function.now (Fits lowering) arm.body.field-0) arms.now
          × All (HoldsInTask ranged.function.now (Fits lowering)) tasks.old
    }
    ensures passes {
        All (λ arm. PassesBody ranged.function.now marks.now targets arm.body) arms.now
        → Accepts ranged.function.now marks.now tasks.old
        → Accepts ranged.function.now marks.now tasks.new
    }
{
    for arm in arms {
        add_body(ranged, marks, targets, arm.body, tasks);
    }
}

/// Whether each was out of scope until its turn came.
#[inline]
fn declare(marks: &mut [bool], variables: &[Variable]) -> bool
    requires { All (λ x. x.field-0 < length marks.old) variables.now }
    ensures declares { IsTrue result → Declares marks.old variables.now marks.new }
    ensures passes {
        (inside : List Bool)
        → Declares marks.old variables.now inside
        → IsTrue result × (inside ≡ marks.new)
    }
{
    for variable in variables {
        if marks[variable.0 as usize] {
            return false;
        }
        marks[variable.0 as usize] = true;
    }
    true
}

#[inline]
fn unmark(marks: &mut [bool], variables: &[Variable])
    requires { All (λ x. x.field-0 < length marks.old) variables.now }
    ensures { marks.new ≡ unmarked marks.old variables.now }
{
    for variable in variables {
        marks[variable.0 as usize] = false;
    }
}

// What one statement names

#[inline]
fn sees_call(
    ranged: Ranged<'_>,
    marks: &[bool],
    variable: Variable,
    callee: CalleeId,
    operands: Operands,
) -> bool
    requires count { length marks.now ≡ variables_of ranged.function.now }
    requires has { StatementIn ranged.function.now (Statement.Call variable callee operands) }
    ensures {
        (world : World)
        → IsTrue result
          ↔ All
              (IsMarked marks.now)
              (named_by world ranged.function.now (Statement.Call variable callee operands))
    }
{
    if !is_marked(marks, variable) {
        return false;
    }
    sees_callee(ranged, marks, callee) && sees_operands(ranged, marks, ranged.operands(operands))
}

#[inline]
fn sees_write(ranged: Ranged<'_>, marks: &[bool], place: Place, value: Operand) -> bool
    requires count { length marks.now ≡ variables_of ranged.function.now }
    requires has { StatementIn ranged.function.now (Statement.Write place value) }
    ensures {
        (world : World)
        → IsTrue result
          ↔ All
              (IsMarked marks.now)
              (named_by world ranged.function.now (Statement.Write place value))
    }
{
    sees_place(ranged, marks, place) && sees_operand(ranged, marks, value)
}

fn sees_await(ranged: Ranged<'_>, marks: &[bool], it: Await, _on_cancel: Body) -> bool
    requires count { length marks.now ≡ variables_of ranged.function.now }
    requires has { StatementIn ranged.function.now (Statement.Await it _on_cancel) }
    ensures {
        (world : World)
        → IsTrue result
          ↔ All
              (IsMarked marks.now)
              (named_by world ranged.function.now (Statement.Await it _on_cancel))
    }
{
    if !is_marked(marks, it.destination) {
        return false;
    }
    is_marked(marks, it.future) && are_marked(marks, ranged.variables(it.kept))
}

#[inline]
fn sees_rvalue(ranged: Ranged<'_>, marks: &[bool], value: Rvalue) -> bool
    requires count { length marks.now ≡ variables_of ranged.function.now }
    requires has { RvalueIn ranged.function.now value }
    ensures {
        (world : World)
        → IsTrue result ↔ All (IsMarked marks.now) (in_rvalue world ranged.function.now value)
    }
{
    match value {
        Rvalue::Operand(a)
        | Rvalue::Unary(_, a)
        | Rvalue::Cast(a)
        | Rvalue::Repeat(a, _)
        | Rvalue::ToSlice(a, _) => sees_operand(ranged, marks, a),
        Rvalue::Read(place)
        | Rvalue::Take(place)
        | Rvalue::Borrow(_, place)
        | Rvalue::Address(place)
        | Rvalue::VariantOf(place)
        | Rvalue::Reborrow(place) => sees_place(ranged, marks, place),
        Rvalue::Binary(_, a, b) => sees_operand(ranged, marks, a) && sees_operand(ranged, marks, b),
        Rvalue::Construct(_, fields) => sees_operands(ranged, marks, ranged.operands(fields)),
        _ => true,
    }
}

#[inline]
fn sees_note(ranged: Ranged<'_>, marks: &[bool], note: Note) -> bool
    requires count { length marks.now ≡ variables_of ranged.function.now }
    requires has { NoteIn ranged.function.now note }
    ensures {
        (world : World)
        → IsTrue result ↔ All (IsMarked marks.now) (in_note world ranged.function.now note)
    }
{
    match note {
        Note::Mention(place) | Note::Ascribe(place, _, _) | Note::Requires(place, _) => {
            sees_place(ranged, marks, place)
        }
        Note::Ends(variable) | Note::Find(variable) => is_marked(marks, variable),
        Note::Freeze(holder, place) | Note::Reserve(holder, place) => {
            is_marked(marks, holder) && sees_place(ranged, marks, place)
        }
        Note::Prove(_) => true,
    }
}

#[inline]
fn sees_callee(ranged: Ranged<'_>, marks: &[bool], callee: CalleeId) -> bool
    requires count { length marks.now ≡ variables_of ranged.function.now }
    requires has { HasCallee ranged.function.now callee }
    ensures {
        (world : World)
        → IsTrue result
          ↔ All (IsMarked marks.now) (in_callee world ranged.function.now callee)
    }
{
    match ranged.callee(callee) {
        Callee::Indirect(pointer) => is_marked(marks, pointer),
        _ => true,
    }
}

#[inline]
fn sees_operands(ranged: Ranged<'_>, marks: &[bool], operands: &[Operand]) -> bool
    requires count { length marks.now ≡ variables_of ranged.function.now }
    requires has { All (OperandIn ranged.function.now) operands.now }
    ensures {
        (world : World)
        → IsTrue result
          ↔ All
              (IsMarked marks.now)
              (flat_map (in_operand world ranged.function.now) operands.now)
    }
{
    for operand in operands {
        if !sees_operand(ranged, marks, *operand) {
            return false;
        }
    }
    true
}

#[inline]
fn sees_operand(ranged: Ranged<'_>, marks: &[bool], operand: Operand) -> bool
    requires count { length marks.now ≡ variables_of ranged.function.now }
    requires has { OperandIn ranged.function.now operand }
    ensures {
        (world : World)
        → IsTrue result
          ↔ All (IsMarked marks.now) (in_operand world ranged.function.now operand)
    }
{
    match operand {
        Operand::Copy(variable) | Operand::Move(variable) => is_marked(marks, variable),
        Operand::Constant(_, _) => true,
    }
}

#[inline]
fn sees_place(ranged: Ranged<'_>, marks: &[bool], place: Place) -> bool
    requires count { length marks.now ≡ variables_of ranged.function.now }
    requires has { HasPlace ranged.function.now place }
    ensures {
        (world : World)
        → IsTrue result ↔ All (IsMarked marks.now) (on_path world ranged.function.now place)
    }
{
    let mut entry = ranged.places().entry(place);
    while let Some((parent, step)) = entry.from {
        if let Step::Element(index) = step {
            if !is_marked(marks, index) {
                return false;
            }
        }
        entry = ranged.places().entry(parent);
    }
    is_marked(marks, entry.root)
}

fn are_marked(marks: &[bool], variables: &[Variable]) -> bool
    requires { All (λ x. x.field-0 < length marks.now) variables.now }
    ensures { IsTrue result ↔ All (IsMarked marks.now) variables.now }
{
    for variable in variables {
        if !is_marked(marks, *variable) {
            return false;
        }
    }
    true
}

#[inline]
fn is_marked(marks: &[bool], variable: Variable) -> bool
    requires { variable.field-0 < length marks.now }
    ensures { IsTrue result ↔ IsMarked marks.now variable }
{
    marks[variable.0 as usize]
}
