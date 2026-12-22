// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads the statements that have no body, and after which control goes on.

ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Meaning use operand_of, place_of, rvalue_of };
ghost {
  from Rattle.specializer.specs.Internal.Decoding use
    CanExtend, Extended, HasMarks, HasStatement, IsFirstLeaf, IsResolved, SameCounts, StartsWith,
    Step, call_of
};
ghost { from Rattle.specializer.specs.Internal.Terms.Steps use HasTable, IfFound, Leaves, Steps };
ghost { from Rattle.specializer.specs.Internal.Terms.Table use graph_of };
ghost { from Rattle.specializer_rules.specs.Decoded use ReadsStatement };
ghost { use RattleLanguage.Syntax };
ghost { from RattleSpecializer.Meaning use aligned_as };
ghost { from std.List use reverse };

use super::leaves::{is_removable, read_other};
use super::values::{read_list, read_operand, read_place, read_rvalue};
use super::{Decoder, add_site};
use crate::builder::{Builder, memory};
use crate::code::{ALIGNED, Op, UNALIGNED, instruction};
use crate::mapping::is_unaligned;
use crate::table::NONE;
use crate::terms::{CLOSED, TermId, Terms, evaluate, own};
use mir::{Body, FunctionRef, List, Local, Operand, Place, Projection, Rvalue};

/// `rest` starts with the statement, here and below.
#[never_panics]
pub(super) fn read_assign<'a, level l>(
    b: &mut Builder<'a>,
    d: &mut Decoder,
    target: Local,
    rvalue: &Rvalue<'a>,
    rest: Body<'a>,
)
where
    l >= 1,
    logic l
    requires can { CanExtend b.old × HasStatement (body_of rest) }
    requires marks { HasMarks b.old d.old }
    ensures whole { Extended [] b.old b.new [] }
    ensures targets { d.new.targets ≡ d.old.targets }
    ensures counts { SameCounts b.old b.new d.old d.new }
    ensures step {
        Step
          (StartsWith (body_of rest) (Syntax.assign target (rvalue_of rvalue.now)))
          Unit b.old b.new d.old d.new
          λ scene source watched old new.
            ReadsStatement scene source watched
              (reverse d.old.targets)
              old new
              (Syntax.assign target (rvalue_of rvalue.now))
    }
{
    let Some(variable) = b.variables.find(target) else {
        d.is_supported = false;
        return;
    };
    let ty = variable.ty;
    match read_rvalue(b, d, rvalue, ty) {
        Some(value) => b.set(target, value),
        None => copy_leaf(b, d, target, rest, is_removable(rvalue)),
    }
}

#[never_panics]
pub(super) fn read_store<'a, level l>(
    b: &mut Builder<'a>,
    d: &mut Decoder,
    place: &Place<'a>,
    value: Operand,
)
where
    l >= 1,
    logic l
    requires { CanExtend b.old }
    ensures whole { Extended [] b.old b.new [] }
    ensures targets { d.new.targets ≡ d.old.targets }
    ensures counts { SameCounts b.old b.new d.old d.new }
    ensures step {
        Step Unit Unit b.old b.new d.old d.new λ scene source watched old new.
          ReadsStatement scene source watched
            (reverse d.old.targets)
            old new
            (Syntax.store (place_of place.now) (operand_of value))
    }
{
    let (base, alignment) = without_alignment(place);
    let (address, ty) = read_place(b, d, &base, true);
    let value = read_operand(b, d, value);
    memory::access(b, instruction(Op::Store, alignment, address, value, ty));
}

/// The place that a store's row points to, and what it has for a type.
#[never_panics]
fn without_alignment<'a>(place: &Place<'a>) -> (Place<'a>, u32)
    ensures { place_of place.now ≡ aligned_as (eqb result.1 0) (place_of result.0) }
{
    if !is_unaligned(place) {
        return (with_steps(place, place.projections.clone()), ALIGNED);
    }
    (with_steps(place, List::empty()), UNALIGNED)
}

#[never_panics]
fn with_steps<'a>(place: &Place<'a>, projections: List<'a, Projection>) -> Place<'a>
    ensures { result ≡ record place.now { projections = projections } }
{
    Place {
        pointer: place.pointer,
        ty: place.ty,
        projections,
    }
}

#[never_panics]
pub(super) fn copy_leaf<'a, level l>(
    b: &mut Builder<'a>,
    d: &mut Decoder,
    target: Local,
    rest: Body<'a>,
    is_pure: bool,
)
where
    l >= 1,
    logic l
    requires can { CanExtend b.old × HasStatement (body_of rest) }
    requires marks { HasMarks b.old d.old }
    ensures whole { Extended [] b.old b.new [] }
    ensures targets { d.new.targets ≡ d.old.targets }
    ensures counts { SameCounts b.old b.new d.old d.new }
    ensures step {
        (leaf : Syntax.Statement)
        → Step
            (IsFirstLeaf (body_of rest) leaf target is_pure)
            Unit b.old b.new d.old d.new
            λ scene source watched old new.
              ReadsStatement scene source watched (reverse d.old.targets) old new leaf
    }
{
    let Some(variable) = b.variables.find(target) else {
        d.is_supported = false;
        return;
    };
    let ty = variable.ty;
    let value = read_other(b, d, rest, ty, is_pure);
    b.set(target, value);
}

#[never_panics]
pub(super) fn read_call<'a, level l>(
    b: &mut Builder<'a>,
    d: &mut Decoder,
    target: Local,
    callee: &FunctionRef<'_>,
    arguments: &List<'_, Operand>,
    rest: Body<'a>,
)
where
    l >= 1,
    logic l
    requires can { CanExtend b.old × HasStatement (body_of rest) }
    requires marks { HasMarks b.old d.old }
    ensures whole { Extended [] b.old b.new [] }
    ensures targets { d.new.targets ≡ d.old.targets }
    ensures counts { SameCounts b.old b.new d.old d.new }
    ensures step {
        Step
          (StartsWith (body_of rest) (call_of target callee.now arguments.now))
          Unit b.old b.new d.old d.new
          λ scene source watched old new.
            ReadsStatement scene source watched
              (reverse d.old.targets)
              old new
              (call_of target callee.now arguments.now)
    }
{
    let Some(variable) = b.variables.find(target) else {
        d.is_supported = false;
        return;
    };
    let ty = variable.ty;
    let Some(callee) = own::own_callee(&mut b.terms, callee) else {
        return copy_leaf(b, d, target, rest, false);
    };
    let callee = resolve(&mut b.terms, callee, d.is_closed);
    if callee == NONE {
        d.is_supported = false;
        return;
    }
    add_site(d, callee);

    let list = read_list(b, d, arguments.clone());
    let value = b.perform(instruction(Op::Call, ty, list.start, list.len, callee));
    b.set(target, value);
}

/// A closed function calls a value.
#[inline(always)]
#[never_panics]
fn resolve(terms: &mut Terms<'_>, callee: TermId, is_closed: bool) -> TermId
    requires { (callee < length terms.old.nodes) × HasTable terms.old }
    ensures steps {
        Steps terms.old terms.new λ declarations.
          IfFound result (IsResolved declarations (graph_of terms.new) is_closed callee result)
    }
    ensures leaves { Leaves terms.old terms.new }
{
    if is_closed {
        evaluate::value(terms, callee, CLOSED)
    } else {
        callee
    }
}
