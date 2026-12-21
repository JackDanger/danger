// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rewrites an assignment, given the function's new variables.

ghost { from Rattle.mir.specs.Bodies use append, body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use intrinsic_of, ty_of };
ghost {
  from Rattle.mir.types use body-Statement as Statement_variants_, rvalue-Rvalue as Rvalue_variants_
};
ghost { from Rattle.one_thread.specs.Pass use statement_is_alone };
ghost { from Rattle.plain_atomics.specs.Rewriting use Extends, HasPair, HasRoom, Updates };
ghost { from Rattle.plain_atomics.specs.Sites use exchanging, fetching, swapping };
ghost {
  from Rattle.plain_atomics.specs.Surveyed use Covers, IsPaired, IsUpdate, StatementHasUpdate
};
ghost { from RattleLemmas.Options use IfSome, OnNone };
ghost { from RattleLemmas.Tests use OnFalse, OnTrue };
ghost { from RattleOneThread.Plain use is_integer };

use mir::{BinaryOp, Body, BodyBuf, Intrinsic, List, Local, Operand, Place, Rvalue, Statement, Ty};

/// A `bool`, and then pairs of integers. They are numbered from `first`.
#[derive(Clone, Copy)]
pub(crate) struct Variables<'v> {
    pub(crate) first: Local,
    pub(crate) types: &'v [Ty],
}

/// The integer that an intrinsic reads and writes at once. A lone load or store is already cheap.
pub(crate) fn updated(name: &Intrinsic<'_>) -> Option<Ty>
    ensures updates { IfSome result (Updates name.now) }
    ensures misses { OnNone result (Covers [] λ ty. IsUpdate ty (intrinsic_of name.now)) }
{
    let ty = match name {
        Intrinsic::Swap(_, ty) => *ty,
        Intrinsic::Fetch(_, _, ty) => *ty,
        Intrinsic::CompareExchange(_, ty) => *ty,
        _ => return None,
    };
    match ty {
        Ty::Int(_) | Ty::Usize | Ty::Isize => Some(ty),
        _ => None,
    }
}

fn is_same_integer(a: Ty, b: Ty) -> bool
    ensures same { OnTrue result (ty_of a ≡ ty_of b) }
    ensures differ { OnFalse result (is_integer (ty_of b) ≡ true → ¬ (ty_of a ≡ ty_of b)) }
{
    match (a, b) {
        (Ty::Int(x), Ty::Int(y)) => x.width() == y.width() && x.is_signed() == y.is_signed(),
        (Ty::Usize, Ty::Usize) => true,
        (Ty::Isize, Ty::Isize) => true,
        _ => false,
    }
}

pub(crate) fn find_pair(tys: &[Ty], ty: Ty) -> Option<usize>
    ensures finds { IfSome result (HasPair tys.now ty) }
    ensures misses { OnNone result (is_integer (ty_of ty) ≡ true → ¬ IsPaired tys.now ty) }
{
    for index in 1..tys.len() {
        if is_same_integer(tys[index - 1], ty) && is_same_integer(tys[index], ty) {
            return Some(index - 1);
        }
    }
    None
}

fn pair_of(tys: &[Ty], ty: Ty) -> usize
    requires integer { is_integer (ty_of ty) ≡ true }
    requires paired { IsPaired tys.now ty }
    ensures { HasPair tys.now ty result }
{
    find_pair(tys, ty).unwrap()
}

pub(crate) fn plain_assign(target: Local, rvalue: Rvalue<'_>, new: Variables<'_>, out: &mut BodyBuf)
    requires room { HasRoom new }
    requires alone { statement_is_alone (statement_of (Statement_variants_.Assign target rvalue)) ≡ true }
    requires covered {
        Covers new.types.now
          λ ty. StatementHasUpdate ty (statement_of (Statement_variants_.Assign target rvalue))
    }
    ensures {
        Extends new
          (statement_of (Statement_variants_.Assign target rvalue))
          (body_of out.old)
          (body_of out.new)
    }
{
    if !plain_rvalue(target, &rvalue, new, out) {
        out.push(&Statement::Assign(target, rvalue));
    }
}

/// Writes nothing unless it returns `true`.
fn plain_rvalue(target: Local, rvalue: &Rvalue<'_>, new: Variables<'_>, out: &mut BodyBuf) -> bool
    requires room { HasRoom new }
    requires covered {
        Covers new.types.now
          λ ty. StatementHasUpdate ty (statement_of (Statement_variants_.Assign target rvalue.now))
    }
    ensures writes {
        OnTrue result (
          Extends new
            (statement_of (Statement_variants_.Assign target rvalue.now))
            (body_of out.old)
            (body_of out.new))
    }
    ensures skips { OnFalse result (out.new ≡ out.old) }
{
    match rvalue {
        Rvalue::Intrinsic(name, operands) => plain_update(target, name, operands.clone(), new, out),
        _ => false,
    }
}

/// Writes nothing unless it returns `true`.
fn plain_update(
    target: Local,
    name: &Intrinsic<'_>,
    mut operands: List<'_, Operand>,
    new: Variables<'_>,
    out: &mut BodyBuf,
) -> bool
    requires room { HasRoom new }
    requires covered { Covers new.types.now λ ty. IsUpdate ty (intrinsic_of name.now) }
    ensures writes {
        OnTrue result (
          Extends new
            (statement_of (Statement_variants_.Assign target (Rvalue_variants_.Intrinsic name.now operands)))
            (body_of out.old)
            (body_of out.new))
    }
    ensures skips { OnFalse result (out.new ≡ out.old) }
{
    let Some(ty) = updated(name) else {
        return false;
    };
    let position = pair_of(new.types, ty);
    let site = Site {
        target,
        old: new.first + position as u32,
        ty,
    };

    let (first, second) = (operands.next(), operands.next());
    let (third, fourth) = (operands.next(), operands.next());
    match (name, first, second, third, fourth) {
        (Intrinsic::Swap(..), Some(pointer), Some(given), None, _) => {
            write_swap(site, pointer, given, out);
            true
        }
        (Intrinsic::Fetch(op, ..), Some(pointer), Some(given), None, _) => {
            write_fetch(site, *op, pointer, given, site.old + 1, out);
            true
        }
        (Intrinsic::CompareExchange(..), Some(pointer), Some(expected), Some(given), None) => {
            write_exchange(site, pointer, expected, given, new.first, out);
            true
        }
        _ => false,
    }
}

/// The update gives `target` the integer that it loads into `old`.
#[derive(Clone, Copy)]
pub(crate) struct Site {
    target: Local,
    old: Local,
    ty: Ty,
}

fn write_swap(site: Site, pointer: Operand, given: Operand, out: &mut BodyBuf)
    ensures { body_of out.new ≡ append (body_of out.old) (swapping site pointer given) }
{
    out.push(&Statement::Assign(site.old, Rvalue::Load(whole(pointer, site.ty))));
    out.push(&Statement::Store(whole(pointer, site.ty), given));
    out.push(&Statement::Assign(site.target, Rvalue::Operand(Operand::Copy(site.old))));
}

fn write_fetch(
    site: Site,
    op: BinaryOp,
    pointer: Operand,
    given: Operand,
    sum: Local,
    out: &mut BodyBuf,
)
    ensures { body_of out.new ≡ append (body_of out.old) (fetching site op pointer given sum) }
{
    let computed = Rvalue::Binary(op, site.ty, Operand::Copy(site.old), given);
    out.push(&Statement::Assign(site.old, Rvalue::Load(whole(pointer, site.ty))));
    out.push(&Statement::Assign(sum, computed));
    out.push(&Statement::Store(whole(pointer, site.ty), Operand::Copy(sum)));
    out.push(&Statement::Assign(site.target, Rvalue::Operand(Operand::Copy(site.old))));
}

fn write_exchange(
    site: Site,
    pointer: Operand,
    expected: Operand,
    given: Operand,
    test: Local,
    out: &mut BodyBuf,
)
    ensures {
        body_of out.new ≡ append (body_of out.old) (exchanging site pointer expected given test)
    }
{
    let is_expected = Rvalue::Binary(BinaryOp::Eq, site.ty, Operand::Copy(site.old), expected);
    let mut store = BodyBuf::new();
    store.push(&Statement::Store(whole(pointer, site.ty), given));
    out.push(&Statement::Assign(site.old, Rvalue::Load(whole(pointer, site.ty))));
    out.push(&Statement::Assign(test, is_expected));
    out.push(&Statement::Cond(Operand::Copy(test), store.as_body(), Body::empty()));
    out.push(&Statement::Assign(site.target, Rvalue::Operand(Operand::Copy(site.old))));
}

fn whole<'a>(pointer: Operand, ty: Ty) -> Place<'a>
    ensures { result ≡ record { pointer = pointer; ty = ty; projections = [] } }
{
    Place {
        pointer,
        ty,
        projections: List::empty(),
    }
}
