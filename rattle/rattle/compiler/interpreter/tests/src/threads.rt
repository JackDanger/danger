// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Spawning, freeing, thread locals and timeouts.

use crate::build::*;
use interpreter::{Fault, Options, Outcome, Program};
use mir::{Declaration, Intrinsic, List, Operand, Ordering, Rvalue, Term, ThreadLocal, Ty};

/// `main` frees a page or its storage, without having seen the child's read of the last byte.
fn early_free(is_mapped: bool) -> Program {
    let mut f = Code::new("main", Ty::Unit);
    let ty = f.ty(Term::FixedArray(U8, 4096));
    let page = if is_mapped {
        f.map_pages(4096)
    } else {
        f.storage(ty)
    };
    let last = f.element(page, ty, 4095);
    f.store(last, U8, constant(U8, 0));
    f.spawn("child", last);
    if is_mapped {
        f.intrinsic(Ty::Unit, Intrinsic::UnmapPages, &[page, long(4096)]);
    }
    f.end_all();
    f.returns(UNIT);

    let mut child = Code::new("child", Ty::Unit);
    let last = child.parameter(Ty::RawPointer);
    child.load(last, U8);
    child.returns(UNIT);
    link(vec![f, child])
}

#[test]
#[unconfined]
fn an_early_free_faults_in_either_order() {
    let expected = [
        Outcome::Returned(0),
        Outcome::Faulted(Fault::DataRace),
        Outcome::Faulted(Fault::UseAfterFree),
    ];
    ends(&early_free(true), &expected);
    ends(&early_free(false), &expected);
}

/// Adds to this thread's copy of `COUNT`, and gives a pointer to it.
fn add_to_count(f: &mut Code, amount: u64) -> Operand {
    let own = f.bind(Ty::NonNull, Rvalue::ThreadLocalPointer(id("COUNT")));
    let old = f.load(own, U64);
    let new = f.binary(ADD, old, long(amount));
    f.store(own, U64, new);
    own
}

/// Adds 5 to its copy. It leaves a pointer to that after the flag, sets the flag and returns.
fn counting_child() -> Code {
    let mut f = Code::new("child", Ty::Unit);
    let flag = f.parameter(Ty::RawPointer);
    let own = add_to_count(&mut f, 5);
    let slot = f.map_address(flag, ADD, 8);
    f.store(slot, Ty::NonNull, own);
    f.intrinsic(
        Ty::Unit,
        Intrinsic::AtomicStore(Ordering::AcquireRelease, U32),
        &[flag, constant(U32, 1)],
    );
    f.intrinsic(Ty::Unit, Intrinsic::Wake, &[flag, constant(U32, 1)]);
    f.returns(UNIT);
    f
}

/// `main` adds 7 to its copy and waits for the child. Then it returns one of the two copies.
fn counters(reads_childs: bool) -> Program {
    let mut f = Code::new("main", U64);
    add_to_count(&mut f, 7);
    let flag = f.map_pages(16);
    f.spawn("child", flag);
    f.await_flag(flag);

    let slot = f.map_address(flag, ADD, 8);
    let copy = if reads_childs {
        f.load(slot, Ty::NonNull)
    } else {
        add_to_count(&mut f, 0)
    };
    let count = f.load(copy, U64);
    f.returns(count);

    let mut program = link(vec![f, counting_child()]);
    declare(
        &mut program,
        "COUNT",
        Declaration::ThreadLocal(ThreadLocal {
            terms: List::empty(),
            ty: U64,
        }),
    );
    program
}

#[test]
#[unconfined]
fn each_thread_has_a_copy_until_it_ends() {
    gives(&counters(false), 7);

    let found = outcomes(&counters(true), Options::new(), 1000);
    assert!(
        found.contains(&Outcome::Returned(5))
            && found.contains(&Outcome::Faulted(Fault::UseAfterFree))
    );
}

fn waits_alone(timeout: &[Operand]) -> Program {
    let mut f = Code::new("main", Ty::Unit);
    let mut operands = vec![f.map_pages(4), constant(U32, 0)];
    operands.extend_from_slice(timeout);
    f.intrinsic(Ty::Unit, Intrinsic::Wait, &operands);
    f.returns(UNIT);
    link(vec![f])
}

#[test]
#[unconfined]
fn a_timeout_needs_no_waker() {
    ends(&waits_alone(&[]), &[Outcome::Deadlocked]);
    gives(&waits_alone(&[long(1000)]), 0);
}

/// `main` returns whether the child started.
fn with_stack(stack_size: Operand) -> Program {
    let mut f = Code::new("main", Ty::Bool);
    let page = f.map_pages(1);
    let entry = f.function_pointer("child");
    let started = f.intrinsic(Ty::Bool, Intrinsic::Spawn, &[entry, page, stack_size]);
    f.returns(started);

    let mut child = Code::new("child", Ty::Unit);
    child.parameter(Ty::RawPointer);
    child.returns(UNIT);
    link(vec![f, child])
}

#[test]
#[unconfined]
fn a_stack_size_is_any_u64() {
    gives(&with_stack(long(0)), 1);
    gives(&with_stack(long(65536)), 1);
    ends(
        &with_stack(constant(U8, 1)),
        &[Outcome::Faulted(Fault::InvalidOperands)],
    );
}

#[test]
#[unconfined]
fn only_an_unreliable_platform_refuses() {
    let mut f = Code::new("main", Ty::Bool);
    let page = f.map_pages(1);
    f.load(page, U8);
    let started = f.spawn("child", page);
    f.returns(started);

    let mut child = Code::new("child", Ty::Unit);
    child.parameter(Ty::RawPointer);
    child.returns(UNIT);

    let program = link(vec![f, child]);
    gives(&program, 1);

    let mut options = Options::new();
    options.is_unreliable = true;
    let found = outcomes(&program, options, 200);
    assert!(
        found.contains(&Outcome::Faulted(Fault::NoProvenance))
            && found.contains(&Outcome::Returned(0))
    );
}
