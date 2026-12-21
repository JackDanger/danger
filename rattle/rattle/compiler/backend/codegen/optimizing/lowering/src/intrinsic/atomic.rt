// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Atomic operations and the fence.

ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.mid.types use Operand as Word };
ghost { from Rattle.mir.specs.Meaning use binary_op_of, intrinsic_of, ty_of };
ghost { from Rattle.to_mid.specs.Internal.Builtins.Acting use IsLaidOutBy, Performs };
ghost { from Rattle.to_mid.specs.Internal.Builtins.Atomics use HasKind, HasWidth, is_retried };
ghost { from Rattle.to_mid.specs.Internal.Builtins.Intrinsics use is_atomic, takes };
ghost { from Rattle.to_mid.specs.Internal.Existing use CallsFor, Has, HasWords, IsSound, Makes };
ghost { use Rattle.to_mid.specs.Internal.Slots };
ghost { from Rattle.to_mid.specs.Internal.Slots use as_int, is_integral };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use Gives };
ghost { from Rattle.to_mid.types use scalar-Scalar as Scalar };
ghost { from RattleDenotation.Context use Context };
ghost { use RattleLanguage.Syntax as Mir };

use crate::Declined;
use crate::builder::{Builder, Word, number, test, word};
use crate::call::words;
use crate::intrinsic::{decline, nth};
use crate::operator::{integer, overflow};
use crate::place::address;
use crate::scalar::{Int, Scalar, U8};
use ids::{Atomic, Class};
use layout::{Kind, Layouts};
use machine::Width;
use mid::{BinOp, Cond};
use mir::{BinaryOp, Intrinsic, Mode, Ordering, Ty};
use o3_graph::Target;

/// The answer may have any bits beyond the value's own.
pub(crate) fn operate<level l>(
    out: &mut Builder,
    layouts: &Layouts,
    intrinsic: &Intrinsic<'_>,
    words: &[Word],
) -> Word
where
    l >= 1,
    logic l
    requires exist { HasWords out.old words.now × IsSound out.old }
    requires given { takes intrinsic.now (length words.now) ≡ true }
    requires kind { is_atomic intrinsic.now ≡ true }
    ensures value {
        Performs out.old out.new
          (λ it _. IsLaidOutBy layouts.now it.context)
          (intrinsic_of intrinsic.now)
          words.now result
    }
    ensures exists { CallsFor out.old out.new result }
{
    match *intrinsic {
        Intrinsic::AtomicLoad(_, ty) => {
            let Some(w) = width(layouts, ty) else {
                return decline(out, Declined::Operator);
            };
            load(out, w, words)
        }
        Intrinsic::AtomicStore(Ordering::AcquireRelease, ty) => {
            let Some(w) = width(layouts, ty) else {
                return decline(out, Declined::Operator);
            };
            release(out, w, words)
        }
        Intrinsic::AtomicStore(Ordering::SeqCst, ty) => {
            let Some(w) = width(layouts, ty) else {
                return decline(out, Declined::Operator);
            };
            swap(out, w, words)
        }
        Intrinsic::Swap(_, ty) => {
            let Some(w) = width(layouts, ty) else {
                return decline(out, Declined::Operator);
            };
            swap(out, w, words)
        }
        Intrinsic::CompareExchange(_, ty) => {
            let Some(w) = width(layouts, ty) else {
                return decline(out, Declined::Operator);
            };
            compare_exchange(out, w, words)
        }
        Intrinsic::Fetch(op, _, ty) => {
            let Some(scalar) = kind(layouts, ty) else {
                return decline(out, Declined::Operator);
            };
            fetch(out, op, scalar, nth(words, 0), nth(words, 1))
        }
        Intrinsic::Fence => fence(out),
        _ => unreachable!(),
    }
}

fn width(layouts: &Layouts, ty: Ty) -> Option<Width>
    ensures {
        (w : Width) (context : Context)
        → result ≡ Some w
        → IsLaidOutBy layouts.now context
        → HasWidth (ty_of ty) w context
    }
{
    match kind(layouts, ty) {
        Some(Scalar::Int(int)) => Some(int.width),
        Some(Scalar::Bool) => Some(Width::W8),
        _ => None,
    }
}

fn kind(layouts: &Layouts, ty: Ty) -> Option<Scalar>
    ensures {
        (scalar : Scalar) (context : Context)
        → result ≡ Some scalar
        → IsLaidOutBy layouts.now context
        → HasKind (ty_of ty) scalar context
    }
{
    let Some(shape) = layouts.shape(ty) else {
        return None;
    };
    let Kind::Scalar(own) = layouts.kind(shape) else {
        return None;
    };
    Scalar::of(own)
}

fn load<level l>(out: &mut Builder, w: Width, words: &[Word]) -> Word
where
    l >= 1,
    logic l
    requires { HasWords out.old words.now × IsSound out.old }
    ensures value {
        (order : Mir.Ordering) (ty : Mir.Ty)
        → Performs out.old out.new
            (λ it _. HasWidth ty w it.context)
            (Mir.atomic_load order ty)
            words.now result
    }
    ensures exists { CallsFor out.old out.new result }
{
    words::call_with_words(out, Target::Atomic(Atomic::LoadAt { w }), words)
}

fn release<level l>(out: &mut Builder, w: Width, words: &[Word]) -> Word
where
    l >= 1,
    logic l
    requires { HasWords out.old words.now × IsSound out.old }
    ensures value {
        (ty : Mir.Ty)
        → Performs out.old out.new
            (λ it _. HasWidth ty w it.context)
            (Mir.atomic_store Mir.acquire_release ty)
            words.now result
    }
    ensures exists { CallsFor out.old out.new result }
{
    words::call_for_effect(out, Target::ReleaseStore(w), words);
    number(0)
}

fn swap<level l>(out: &mut Builder, w: Width, words: &[Word]) -> Word
where
    l >= 1,
    logic l
    requires { HasWords out.old words.now × IsSound out.old }
    ensures swaps {
        (order : Mir.Ordering) (ty : Mir.Ty)
        → Performs out.old out.new
            (λ it _. HasWidth ty w it.context)
            (Mir.swap order ty)
            words.now result
    }
    ensures stores {
        (ty : Mir.Ty)
        → Performs out.old out.new
            (λ it _. HasWidth ty w it.context)
            (Mir.atomic_store Mir.seq_cst ty)
            words.now result
    }
    ensures exists { CallsFor out.old out.new result }
{
    words::call_with_words(out, Target::Atomic(Atomic::SwapAt { w }), words)
}

fn compare_exchange<level l>(out: &mut Builder, w: Width, words: &[Word]) -> Word
where
    l >= 1,
    logic l
    requires { HasWords out.old words.now × IsSound out.old }
    ensures value {
        (order : Mir.Ordering) (ty : Mir.Ty)
        → Performs out.old out.new
            (λ it _. HasWidth ty w it.context)
            (Mir.compare_exchange order ty)
            words.now result
    }
    ensures exists { CallsFor out.old out.new result }
{
    words::call_with_words(out, Target::Atomic(Atomic::CompareSwapAt { w }), words)
}

fn fence<level l>(out: &mut Builder) -> Word
where
    l >= 1,
    logic l
    requires { IsSound out.old }
    ensures value {
        (words : List Word) → Performs out.old out.new (λ _ _. Unit) Mir.fence words result
    }
    ensures exists { CallsFor out.old out.new result }
{
    let unused = out.allocate(8);
    let pointer = address::pointer(out, unused);
    let swap = Target::Atomic(Atomic::SwapAt { w: Width::W8 });
    words::call_with_words(out, swap, &[pointer, number(0)])
}

fn fetch<level l>(
    out: &mut Builder,
    op: BinaryOp,
    scalar: Scalar,
    pointer: Word,
    operand: Word,
) -> Word
where
    l >= 1,
    logic l
    requires { Has out.old pointer × Has out.old operand × IsSound out.old }
    ensures value {
        (order : Mir.Ordering) (ty : Mir.Ty)
        → Performs out.old out.new
            (λ it _. HasKind ty scalar it.context)
            (Mir.fetch (binary_op_of op) order ty)
            [ pointer, operand ]
            result
    }
    ensures exists { CallsFor out.old out.new result }
{
    if let Scalar::Long(_) | Scalar::Float(..) = scalar {
        return decline(out, Declined::Operator);
    }
    let int = as_int(scalar);
    let add = Target::Atomic(Atomic::AddAt { w: int.width });

    match op {
        BinaryOp::Add(Mode::Wrapping) => words::call_with_words(out, add, &[pointer, operand]),
        BinaryOp::Sub(Mode::Wrapping) => {
            let negated = overflow::wrapping(out, BinOp::Sub, int, number(0), operand);
            words::call_with_words(out, add, &[pointer, negated])
        }
        _ => {
            if !is_retried(op) {
                return decline(out, Declined::Operator);
            }
            fetch_by_retrying(out, op, scalar, pointer, operand)
        }
    }
}

fn as_int(scalar: Scalar) -> Int
    requires { is_integral scalar ≡ true }
    ensures { result ≡ as_int scalar }
{
    match scalar {
        Scalar::Int(int) => int,
        Scalar::Bool => U8,
        _ => unreachable!(),
    }
}

fn is_retried(op: BinaryOp) -> bool
    ensures { result ≡ is_retried op }
{
    match op {
        BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor | BinaryOp::BitNand => true,
        BinaryOp::Min(Mode::Strict) | BinaryOp::Max(Mode::Strict) => true,
        _ => false,
    }
}

fn fetch_by_retrying<level l>(
    out: &mut Builder,
    op: BinaryOp,
    scalar: Scalar,
    pointer: Word,
    operand: Word,
) -> Word
where
    l >= 1,
    logic l
    requires exist { Has out.old pointer × Has out.old operand × IsSound out.old }
    requires given { is_integral scalar ≡ true }
    ensures value {
        (order : Mir.Ordering) (ty : Mir.Ty)
        → is_retried op ≡ true
        → Performs out.old out.new
            (λ it _. HasKind ty scalar it.context)
            (Mir.fetch (binary_op_of op) order ty)
            [ pointer, operand ]
            result
    }
    ensures exists { CallsFor out.old out.new result }
{
    let w = as_int(scalar).width;
    let loaded = words::call_with_words(out, Target::Atomic(Atomic::LoadAt { w }), &[pointer]);
    let guess = out.fresh(Class::Int);
    out.set(guess, loaded);
    let retry = out.new_label();
    out.bind(retry);

    let old = out.truncate(w, word(guess));
    let new = apply(out, op, scalar, old, operand);

    let found = words::call_with_words(
        out,
        Target::Atomic(Atomic::CompareSwapAt { w }),
        &[pointer, old, new],
    );
    let done = out.skip_unless(test(Cond::Ne, w, found, old));
    out.set(guess, found);
    out.jump(retry);
    out.bind(done);
    old
}

fn apply(out: &mut Builder, op: BinaryOp, scalar: Scalar, old: Word, given: Word) -> Word
    requires exist { Has out.old old × Has out.old given }
    requires kind { is_integral scalar ≡ true }
    ensures value {
        is_retried op ≡ true
        → Gives out.old out.new result
            λ regs. Slots.operate scalar op (operand regs old) (operand regs given)
    }
    ensures exists { Makes out.old out.new result }
{
    match scalar {
        Scalar::Int(int) => integer::integer_binary(out, op, int, old, given),
        Scalar::Bool => integer::bool_binary(out, op, old, given),
        _ => unreachable!(),
    }
}
