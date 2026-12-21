// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Intrinsics that involve an open type.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Meaning use intrinsic_of, operand_of };
ghost { from Rattle.mir.types use rvalue-Operand as Operand };
ghost { from Rattle.o3_tracking.specs.Admitting use flag_is_closed };
ghost { from Rattle.to_mid.specs.Internal.Control.Walking use IsClosed };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Closes, Has, HasRegister, HoldsFrame, IsOpen, IsSet as IsSet_, IsSound, Knows, Stays, greatest,
    named_by
};
ghost { use Rattle.to_mid.specs.Internal.Shared.Closing };
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Opening use
    AssignsOpen, EndsStride, IsUninit, MeasuresOperand
};
ghost { from Rattle.to_mid.specs.Internal.Shared.Routing use IsLoose, IsOpenLocal };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.List use List as Many, map };

use super::{Shared, assign, closed, copy, frame};
use crate::builder::{Builder, Word, is_true, number, word};
use crate::call::words;
use crate::function::Lowering;
use crate::loans::Source;
use crate::place::bulk::Counted;
use crate::place::{address, bulk};
use crate::{Declined, loans, statement};
use mid::BinOp;
use mir::{Intrinsic, List, Local, Operand};
use o3_graph::Target;

pub(super) fn lower<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    intrinsic: &Intrinsic<'_>,
    mut operands: List<'_, Operand>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (suc local)
        × Knows pass.old (greatest named_by operands)
    }
    ensures value {
        let name = intrinsic_of intrinsic.now in
        let sources = map operand_of operands in
        Closing.Closes pass.old shared.old true (λ is_open. flag_is_closed is_open name sources)
        → AssignsOpen pass.old pass.new
            (record shared.old { is_borrowing = false })
            shared.new local
            (Mir.intrinsic name sources)
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    shared.is_borrowing = false;
    let Some(first) = operands.next() else {
        return pass.out.declined = Some(Declined::IllTyped);
    };
    match intrinsic {
        Intrinsic::Transmute(..) => assign::copy(pass, shared, local, first),
        Intrinsic::Repeat(_) => repeat(pass, shared, local, first),
        Intrinsic::Select(_) => choose(pass, shared, local, first, operands),
        Intrinsic::BlackBox(_) => black_box(pass, shared, local, first),
        _ => pass.out.declined = Some(Declined::Generic),
    }
}

fn black_box<level l>(pass: &mut Lowering<'_>, shared: &mut Shared, local: Local, operand: Operand)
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
    ensures value {
        (ty : Mir.Ty) (rest : Many Mir.Operand)
        → AssignsOpen pass.old pass.new shared.old shared.new local
            (Mir.intrinsic (Mir.black_box ty) (operand_of operand ∷ rest))
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    assign::copy(pass, shared, local, operand);
    loans::forget(&mut pass.loans, Source::Memory);
    words::call_for_effect(&mut pass.out, Target::Opaque, &[]);
}

fn choose<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    condition: Operand,
    mut choices: List<'_, Operand>,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by condition)
        × Knows pass.old (greatest named_by choices)
    }
    requires loose { IsLoose shared.old local }
    ensures value {
        IsClosed pass.old shared.old (operand_of condition)
        → (ty : Mir.Ty)
        → AssignsOpen pass.old pass.new shared.old shared.new local (
            Mir.intrinsic
              (Mir.Intrinsic.select ty)
              (operand_of condition ∷ map operand_of choices))
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    let (Some(on_true), Some(on_false)) = (choices.next(), choices.next()) else {
        return pass.out.declined = Some(Declined::IllTyped);
    };
    let flag = pass.word(condition);
    let done = pass.out.new_label();
    let otherwise = pass.out.skip_unless(is_true(flag));
    let before = loans::copy(&pass.loans);

    assign::copy(pass, shared, local, on_true);
    pass.out.jump(done);
    let after = std::mem::replace(&mut pass.loans, before);

    pass.out.bind(otherwise);
    assign::copy(pass, shared, local, on_false);
    statement::join(pass, after);
    pass.out.bind(done);
}

fn repeat<level l>(pass: &mut Lowering<'_>, shared: &mut Shared, local: Local, element: Operand)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by element)
    }
    ensures value {
        (ty : Mir.Ty) (rest : Many Mir.Operand)
        → AssignsOpen pass.old pass.new shared.old shared.new local
            (Mir.intrinsic (Mir.Intrinsic.repeat ty) (operand_of element ∷ rest))
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    if !shared.is_open(pass, Operand::Copy(local)) {
        return pass.out.declined = Some(Declined::Generic);
    }
    if is_uninit(pass, shared, element) {
        return repeat_uninit(pass, shared, local);
    }
    let size = size_of(pass, shared, Operand::Copy(local));
    let stride = size_of(pass, shared, element);
    let start = frame::buffer(pass, shared, local);
    loans::forget(&mut pass.loans, Source::Buffer(local));

    let offset = bulk::begin_loop(&mut pass.out, size);
    let to = address::index(&mut pass.out, start, word(offset.index), 1);
    copy::write(pass, shared, to, Source::Buffer(local), element);
    end_stride(&mut pass.out, offset, stride);
    copy::end_definition(pass, shared, local, start);
}

/// Its type may not be laid out, but there's nothing to write.
fn repeat_uninit<level l>(pass: &mut Lowering<'_>, shared: &mut Shared, local: Local)
where
    l >= 1,
    logic l
    requires exist { IsSet_ pass.old × HoldsFrame pass.old shared.old × Knows pass.old (suc local) }
    requires open { IsOpenLocal pass.old shared.old local }
    ensures value {
        (element : Operand)
        → IsUninit pass.old shared.old element
        → (ty : Mir.Ty) (rest : Many Mir.Operand)
        → AssignsOpen pass.old pass.new shared.old shared.new local
            (Mir.intrinsic (Mir.Intrinsic.repeat ty) (operand_of element ∷ rest))
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    let start = frame::buffer(pass, shared, local);
    loans::forget(&mut pass.loans, Source::Buffer(local));
    copy::end_definition(pass, shared, local, start);
}

fn is_uninit(pass: &Lowering<'_>, shared: &Shared, operand: Operand) -> bool
    requires { HoldsFrame pass.now shared.now × Knows pass.now (named_by operand) }
    ensures { IsTrue result → IsUninit pass.now shared.now operand }
{
    if let Operand::Copy(_) = operand {
        return false;
    }
    let Some(term) = shared.open_type(pass, operand) else {
        return false;
    };
    closed::is_uninit_term(pass.generics, term)
}

fn end_stride(out: &mut Builder, offset: Counted, stride: Word)
    requires {
        Has out.old stride
        × HasRegister out.old offset.index
        × IsSound out.old
        × IsOpen out.old offset.done
    }
    ensures value { EndsStride out.old out.new offset stride }
    ensures exists { Closes out.old out.new offset.done }
{
    let further = out.whole(BinOp::Add, word(offset.index), stride);
    out.set(offset.index, further);
    out.jump(offset.start);
    out.bind(offset.done);
}

/// Only a local's type is sure to be laid out.
fn size_of<level l>(pass: &mut Lowering<'_>, shared: &Shared, operand: Operand) -> Word
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × HoldsFrame pass.old shared.now × Knows pass.old (named_by operand) }
    ensures value { MeasuresOperand pass.old pass.new shared.now (operand_of operand) result }
    ensures exists { Stays pass.old pass.new × Has pass.new.out result }
{
    match (shared.open_type(pass, operand), operand) {
        (None, _) => number(pass.layouts.layout(pass.shape_of(operand)).size()),
        (Some(term), Operand::Copy(_)) => copy::size_of_term(pass, term),
        _ => {
            pass.out.declined = Some(Declined::Generic);
            number(0)
        }
    }
}
