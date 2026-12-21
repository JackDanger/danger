// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Declines ill-typed and oversized functions before the lowering walks them.
//!
//! MIR checks types as it runs, so a valid function may have an ill-typed statement. This pass
//! looks for some of those first. It may accept a statement that the lowering then declines.

ghost { from Rattle.layout.specs.Internal.Functions use IsCurrent };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.to_mid.specs.Internal.Existing use oversize };
ghost { from Rattle.to_mid.specs.Internal.Shaped use AreSmall };
ghost { from Rattle.to_mid.specs.Internal.Typing use AreCurrent };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsFalse };

mod calls;
mod intrinsics;
mod names;
mod open;
mod operators;
mod places;
mod rvalues;

use crate::function::local_types;
use crate::{Declined, pair};
use layout::{Kind, Layouts, ShapeId};
use limits::MAX_OFFSET;
use mid::{BLOCKS, REGS};
use mir::{Body, Entry, Function, Generics, Local, Operand, Preorder, Statement, Ty};
use names::Named;
use x64_backend::Signatures;

/// What is known of a function before its body is read.
#[derive(Drop)]
struct Context<'a> {
    layouts: &'a Layouts<'a>,
    signatures: &'a Signatures<'a>,
    generics: &'a Generics<'a>,
    tys: Vec<Ty>,
    shapes: Vec<Option<ShapeId>>,
    returns: Ty,
    ghost are_current: { AreCurrent layouts.now shapes },
}

/// Why the function has to be declined before it is lowered.
pub(crate) fn objection<'a>(
    function: &'a Function<'a>,
    layouts: &'a Layouts<'a>,
    signatures: &'a Signatures<'a>,
) -> Option<Declined>
    ensures value {
        result ≡ None → AreSmall layouts.now (function.now.parameters ++ function.now.variables)
    }
    ensures few {
        result ≡ None → length (function.now.parameters ++ function.now.variables) < 2 ^ 32
    }
{
    let tys = local_types(function);
    let context = Context {
        layouts,
        signatures,
        generics: &function.generics,
        shapes: shapes_of(layouts, &tys),
        tys,
        returns: function.result,
    };
    if is_too_large(&context, &function.entry) {
        return Some(Declined::TooLarge);
    }
    if is_lowerable(&context, function) {
        None
    } else {
        Some(Declined::IllTyped)
    }
}

fn shapes_of(layouts: &Layouts<'_>, tys: &[Ty]) -> Vec<Option<ShapeId>>
    ensures { AreCurrent layouts.now result }
{
    let mut shapes = Vec::new();
    for &ty in tys {
        shapes.push(layouts.shape(ty));
    }
    shapes
}

impl<'a> Context<'a> {
    fn is_generic(&self) -> bool {
        self.generics.parameter_count > 0
    }

    fn type_of(&self, operand: Operand) -> Option<Ty> {
        match operand {
            Operand::Copy(local) => self.tys.get(local as usize).copied(),
            Operand::Constant(ty, _) | Operand::WideConstant(ty, _) => Some(ty),
        }
    }

    fn shape_of(&self, operand: Operand) -> Option<ShapeId>
        ensures { IfSome result (IsCurrent self.now.layouts.now) }
    {
        match operand {
            Operand::Copy(local) => *self.shapes.get(local as usize)?,
            Operand::Constant(ty, _) | Operand::WideConstant(ty, _) => self.layouts.shape(ty),
        }
    }

    fn size_of(&self, operand: Operand) -> Option<u64> {
        Some(self.layouts.layout(self.shape_of(operand)?).size())
    }

    /// Whether it is a struct, an enum, an array or a vector.
    fn has_parts(&self, shape: ShapeId) -> bool {
        !matches!(
            self.layouts.kind(shape),
            Kind::Scalar(_) | Kind::MaybeUninit
        )
    }

    fn field_offset(&self, shape: ShapeId, variant: u32, index: u64) -> Option<u64>
        requires { IsCurrent self.now.layouts.now shape }
    {
        self.layouts.find_shape(shape)?.offset(variant, index)
    }

    /// Whether the direct code can take a type, or else the code for open types.
    fn accepts(&self, named: Named) -> bool {
        match named {
            Named::Missing => false,
            Named::Open => self.is_generic(),
            Named::Closed => true,
        }
    }
}

/// The frame or the passes have no room for it, and the lowering's numbers may overflow first.
fn is_too_large(context: &Context<'_>, entry: &Entry<'_>) -> bool
    ensures value { IsFalse result → AreSmall context.now.layouts.now context.now.tys }
    ensures few { IsFalse result → length context.now.tys < 2 ^ 32 }
{
    let labels = match entry {
        Entry::Start => 0,
        Entry::Resume(_, _, labels) => *labels as usize,
    };
    labels > BLOCKS || context.tys.len() > REGS || has_large_local(context.layouts, &context.tys)
}

fn has_large_local(layouts: &Layouts<'_>, tys: &[Ty]) -> bool
    ensures { IsFalse result → AreSmall layouts.now tys.now }
{
    for &ty in tys {
        if is_large(layouts, ty) {
            return true;
        }
    }
    false
}

pub(crate) fn is_large(layouts: &Layouts<'_>, ty: Ty) -> bool
    ensures { IsFalse result → oversize layouts.now (ty_of ty) ≡ 0 }
{
    match layouts.shape(ty) {
        Some(shape) => layouts.layout(shape).size() > MAX_OFFSET as u64,
        None => false,
    }
}

fn is_lowerable(context: &Context<'_>, function: &Function<'_>) -> bool {
    for &ty in &context.tys {
        if !context.accepts(names::ty(context, ty)) {
            return false;
        }
    }
    context.accepts(names::ty(context, context.returns))
        && entry(context, &function.entry, function.body.clone())
        && body(context, function.body.clone())
}

fn entry(context: &Context<'_>, entry: &Entry<'_>, mut body: Body<'_>) -> bool {
    let Entry::Resume(tag, local, labels) = entry else {
        return true;
    };
    let Some(Statement::Label(0)) = body.next() else {
        return false;
    };

    let named = names::local(context, *local).and(names::place(context, tag));
    if *labels == 0 || !context.accepts(named) {
        return false;
    }
    places::is_located(context, tag)
}

fn body(context: &Context<'_>, body: Body<'_>) -> bool {
    let mut walk = Preorder::new(body, ());
    while let Some((next, ())) = walk.next() {
        if !statement(context, &next) {
            return false;
        }
        // The pass declines a `WithWitness` without reading its body.
        if !matches!(next, Statement::WithWitness(..)) {
            walk.enter(&next, ());
        }
    }
    true
}

/// Ignores the statement's bodies. The walk that lowers an `Exit` looks for its block.
fn statement(context: &Context<'_>, statement: &Statement<'_>) -> bool {
    match statement {
        Statement::WithStorage(pointer, ty, _) => storage(context, *pointer, *ty),
        Statement::Cond(tested, ..) | Statement::Switch(tested, ..) => {
            context.accepts(names::operand(context, *tested))
        }
        Statement::Block(_) | Statement::Loop(_) | Statement::Exit(_) => true,
        other => leaf(context, other),
    }
}

/// Direct code declines a type with no layout.
fn storage(context: &Context<'_>, pointer: Local, ty: Ty) -> bool {
    names::local(context, pointer).and(names::ty(context, ty)) != Named::Missing
}

fn leaf(context: &Context<'_>, statement: &Statement<'_>) -> bool {
    match names::leaf(context, statement) {
        Named::Missing => false,
        Named::Open if context.is_generic() => open::leaf(context, statement),
        Named::Open => is_measured_first(context, statement),
        Named::Closed => closed_leaf(context, statement),
    }
}

/// Whether direct code declines the statement as too large before it reads anything else.
fn is_measured_first(context: &Context<'_>, statement: &Statement<'_>) -> bool {
    match statement {
        Statement::Assign(_, rvalue) => names::stated(context, rvalue) == Named::Open,
        Statement::Store(place, _) => names::ty(context, place.ty) == Named::Open,
        _ => false,
    }
}

fn closed_leaf(context: &Context<'_>, statement: &Statement<'_>) -> bool {
    match statement {
        Statement::Assign(local, rvalue) => rvalues::assign(context, *local, rvalue),
        Statement::Store(place, _) => places::is_located(context, place),
        Statement::Bulk(_, _, operands) => operands.len() >= 3,
        Statement::Call(_, callee, operands) => calls::call(context, callee, operands),
        Statement::Return(value) => calls::return_value(context, *value),
        _ => true,
    }
}
