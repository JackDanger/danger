// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Assignments that involve an open type.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Meaning use operand_of, rvalue_of };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    HoldsFrame, IsSet as IsSet_, Knows, Stays, greatest, named_by, named_by_rvalue
};
ghost { from Rattle.to_mid.specs.Internal.Shared.Chains use is_open_in };
ghost { from Rattle.to_mid.specs.Internal.Shared.Closing use WalksOpen };
ghost { from Rattle.to_mid.specs.Internal.Shared.Opening use Copies };
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Routing use IsLoose, MayBorrow, ReadsOpen, SameBorrowing
};
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Tests use IsTrue };

use super::{Shared, access, aggregate, copy, intrinsic, leaves, open_term, taking};
use crate::function::Lowering;
use crate::loans::Need;
use mir::{List, Local, Operand, Rvalue, Statement, Ty};

pub(super) fn assign<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    rvalue: Rvalue<'_>,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by_rvalue rvalue)
    }
    requires begun { MayBorrow pass.old shared.old local }
    ensures value {
        WalksOpen pass.old pass.new shared.old shared.new
          (Mir.assign local (rvalue_of rvalue))
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    if !shared.is_open(pass, Operand::Copy(local)) && !reads_open(pass, shared, &rvalue) {
        return leaves::lower_closed(pass, shared, Statement::Assign(local, rvalue));
    }

    match rvalue {
        Rvalue::Operand(operand) => copy(pass, shared, local, operand),
        Rvalue::Construct(_, variant, fields) => {
            aggregate::construct(pass, shared, local, variant, fields)
        }
        Rvalue::Extract(whole, variant, index) => {
            aggregate::extract(pass, shared, local, whole, variant, index)
        }
        Rvalue::Load(place) => access::load(pass, shared, local, place),
        Rvalue::Intrinsic(intrinsic, operands) => {
            intrinsic::lower(pass, shared, local, &intrinsic, operands)
        }
        other => access::assign_word(pass, shared, local, other),
    }
}

pub(super) fn is_open_type(pass: &Lowering<'_>, ty: Ty) -> bool
    ensures { result ≡ is_open_in pass.now.layouts.now ty }
{
    open_term(pass.layouts, ty).is_some()
}

fn reads_open(pass: &Lowering<'_>, shared: &Shared, rvalue: &Rvalue<'_>) -> bool
    requires { HoldsFrame pass.now shared.now × Knows pass.now (named_by_rvalue rvalue.now) }
    ensures { IsTrue result → ReadsOpen pass.now shared.now rvalue.now }
{
    match rvalue {
        Rvalue::Operand(operand) | Rvalue::Extract(operand, _, _) | Rvalue::VariantOf(operand) => {
            shared.is_open(pass, *operand)
        }
        Rvalue::Construct(_, _, operands) | Rvalue::Intrinsic(_, operands) => {
            any_is_open(pass, shared, operands.clone())
        }
        Rvalue::Load(place) | Rvalue::VariantAt(place) | Rvalue::AddressOf(place) => {
            is_open_type(pass, place.ty)
        }
        Rvalue::SizeOf(ty) | Rvalue::AlignOf(ty) => is_open_type(pass, *ty),
        _ => false,
    }
}

pub(super) fn any_is_open(pass: &Lowering<'_>, shared: &Shared, operands: List<'_, Operand>) -> bool
    requires { HoldsFrame pass.now shared.now × Knows pass.now (greatest named_by operands) }
{
    for operand in operands {
        if shared.is_open(pass, operand) {
            return true;
        }
    }
    false
}

/// The two types may differ.
pub(super) fn copy<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    operand: Operand,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by operand)
    }
    requires loose { IsLoose shared.old local }
    ensures value { Copies pass.old pass.new shared.old shared.new local (operand_of operand) }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
    ensures same { SameBorrowing shared.old shared.new }
{
    if let Some(source) = taking::open_local(pass, shared, operand) {
        let (from, loan) = copy::source(pass, shared, source, Need::Bytes);
        return taking::take(pass, shared, from, loan.passed_to(local, true));
    }
    if shared.is_open(pass, Operand::Copy(local)) {
        return taking::fill(pass, shared, local, operand);
    }
    taking::copy_closed(pass, shared, local, operand);
}
