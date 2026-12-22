// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The statics that are read-only, and the scalars among them.

ghost { from Rattle.folded.specs.Folded use statics_of };
ghost { from Rattle.folded.specs.Listed use AreAmong, IsAmong };
ghost { from Rattle.mir.specs.Items use static_of };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.static_loads.specs.Scalars use AreListed };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleMirOptimizer.Constants use HoldsConstant, is_plain };
ghost { from RattleTables.Table use IsIn };

use codegen::{Named, Unit};
use mir::{Constant, Declaration, PackedDeclaration, Static, Ty};
use std::collections::HashMap;

#[derive(Clone, Copy)]
pub struct Scalar {
    pub ty: Ty,
    pub bits: u128,
}

/// By the static's id.
#[derive(Drop)]
pub(crate) struct Statics<'a> {
    pub(crate) scalars: HashMap<u64, Scalar>,
    pub(crate) read_only: HashMap<u64, &'a PackedDeclaration>,
}

pub(crate) fn statics<'a>(units: &'a [Unit]) -> Statics<'a>
    ensures { AreListed result (statics_of units.now) }
{
    let mut found = Statics {
        scalars: HashMap::new(),
        read_only: HashMap::new(),
    };
    for unit in units {
        add_all(&mut found, unit.declarations());
    }
    found
}

pub(crate) fn statics_among<'a>(declarations: &[&'a PackedDeclaration]) -> Statics<'a>
    ensures {
        (statics : List Syntax.Static)
        → ((it : _) → IsIn it declarations.now → IsAmong it.now statics)
        → AreListed result statics
    }
{
    let mut found = Statics {
        scalars: HashMap::new(),
        read_only: HashMap::new(),
    };
    for declaration in declarations {
        add(&mut found, declaration);
    }
    found
}

fn add_all<'a>(found: &mut Statics<'a>, declarations: &'a [Named<PackedDeclaration>])
    ensures {
        (statics : List Syntax.Static)
        → AreAmong declarations.now statics
        → AreListed found.old statics
        → AreListed found.new statics
    }
{
    for named in declarations {
        add(found, named.item());
    }
}

fn add<'a>(found: &mut Statics<'a>, declaration: &'a PackedDeclaration)
    ensures {
        (statics : List Syntax.Static)
        → IsAmong declaration.now statics
        → AreListed found.old statics
        → AreListed found.new statics
    }
{
    add_read_only(found, declaration);
    add_scalar(found, declaration);
}

fn add_read_only<'a>(found: &mut Statics<'a>, declaration: &'a PackedDeclaration)
    ensures {
        (statics : List Syntax.Static)
        → IsAmong declaration.now statics
        → AreListed found.old statics
        → AreListed found.new statics
    }
{
    let Declaration::Static(item) = declaration.get() else {
        return;
    };
    if !item.writable {
        found.read_only.insert(item.id.to_bits(), declaration);
    }
}

fn add_scalar(found: &mut Statics<'_>, declaration: &PackedDeclaration)
    ensures {
        (statics : List Syntax.Static)
        → IsAmong declaration.now statics
        → AreListed found.old statics
        → AreListed found.new statics
    }
{
    let Declaration::Static(item) = declaration.get() else {
        return;
    };
    let Some(scalar) = scalar_in(&item) else {
        return;
    };
    found.scalars.insert(item.id.to_bits(), scalar);
}

pub fn scalar_in(item: &Static<'_>) -> Option<Scalar>
    ensures { IfSome result λ it. HoldsConstant (static_of item.now) (ty_of it.ty) it.bits }
{
    let Constant::Scalar(ty, bits) = &item.initial else {
        return None;
    };
    if item.writable || item.terms.len() != 0 || !is_same_scalar(item.ty, *ty) {
        return None;
    }
    Some(Scalar {
        ty: *ty,
        bits: *bits,
    })
}

/// Leaves out the types that a term names, which differ from one item to the next.
pub fn is_same_scalar(a: Ty, b: Ty) -> bool
    ensures { IsTrue result → (a ≡ b) × (is_plain (ty_of b) ≡ true) }
{
    match (a, b) {
        (Ty::Int(first), Ty::Int(second)) => first == second,
        (Ty::Float(first), Ty::Float(second)) => first == second,
        (Ty::MaybeNan(first), Ty::MaybeNan(second)) => first == second,
        (Ty::Bool, Ty::Bool) => true,
        (Ty::Usize, Ty::Usize) => true,
        (Ty::Isize, Ty::Isize) => true,
        (Ty::RawPointer, Ty::RawPointer) => true,
        _ => false,
    }
}
