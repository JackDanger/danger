// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types that the one-pass backend has a form for.

ghost { from Rattle.codegen.specs.Internal.Reprs use CoversSignature, EachHasRepr, HasRepr };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use no_repr, repr_of_known };
ghost { from Rattle.x64_refinement.specs.Internal.Layouts use shapes_of };
ghost { from RattleLemmas.Tests use IsTrue };

use layout::{Kind, Layouts};
use mir::{Function, IntTy, List, Ty};

#[never_panics]
pub fn covers_signature(function: &Function<'_>, layouts: &Layouts<'_>) -> bool
    ensures { IsTrue result → CoversSignature function.now layouts.now }
{
    covers_type(function.result, layouts) && covers_types(function.parameters.clone(), layouts)
}

#[never_panics]
fn covers_types(mut types: List<'_, Ty>, layouts: &Layouts<'_>) -> bool
    ensures { IsTrue result → EachHasRepr layouts.now types }
{
    while let Some(ty) = types.next() {
        if !covers_type(ty, layouts) {
            return false;
        }
    }
    true
}

#[never_panics]
fn covers_type(ty: Ty, layouts: &Layouts<'_>) -> bool
    ensures { IsTrue result → HasRepr layouts.now ty }
{
    let Ty::Term(_) = ty else {
        return covers_scalar(ty, layouts);
    };
    let Some(shape) = layouts.shape(ty) else {
        return true;
    };
    match layouts.kind(shape) {
        Kind::Scalar(scalar) => covers_scalar(scalar, layouts),
        _ => true,
    }
}

#[never_panics]
fn covers_scalar(ty: Ty, layouts: &Layouts<'_>) -> bool
    ensures { IsTrue result → ¬ (repr_of_known (shapes_of layouts.now) (ty_of ty) ≡ no_repr) }
{
    match ty {
        Ty::Int(IntTy::U128 | IntTy::I128) => layouts.shape(ty).is_some(),
        Ty::Term(_) => false,
        _ => true,
    }
}
