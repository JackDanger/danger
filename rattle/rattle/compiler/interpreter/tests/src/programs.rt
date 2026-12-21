// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Control flow, calls and function pointers.

use crate::build::*;
use interpreter::{Fault, Options, Outcome, Program};
use mir::{AbortKind, BinaryOp, FunctionRef, Operand, Rvalue, Statement, Ty};

/// `fn factorial(n: u64) -> u64 { if n == 0 { return 1; } n * factorial(n - 1) }`
fn factorial() -> Code {
    let mut f = Code::new("factorial", U64);
    let n = f.parameter(U64);
    f.begin(Scope::IfEqual(n, 0));
    f.returns(long(1));
    f.end();
    let smaller = f.binary(SUB, n, long(1));
    let rest = f.call(U64, function("factorial", &[]), &[smaller]);
    let product = f.binary(MUL, n, rest);
    f.returns(product);
    f
}

#[test]
fn recursion() {
    let run = link(vec![factorial()]).run(id("factorial"), &[5], &Options::new());
    assert_eq!(run.outcome(), Outcome::Returned(120));
}

#[test]
fn a_fault_names_its_reason_function_and_statement() {
    let run = link(vec![factorial()]).run(id("factorial"), &[21], &Options::new());
    assert_eq!(
        format!("{run}"),
        "faulted: Overflow\n  thread 0, in factorial at [4]: an assignment"
    );
}

#[test]
fn a_run_has_limits() {
    let program = link(vec![factorial()]);
    let mut options = Options::new();

    options.limits.max_interpreted_call_depth = 6;
    assert_eq!(
        program.run(id("factorial"), &[5], &options).outcome(),
        Outcome::Returned(120)
    );
    assert_eq!(
        program.run(id("factorial"), &[6], &options).outcome(),
        Outcome::Aborted(AbortKind::StackOverflow)
    );

    options.limits.max_interpreted_steps = 10;
    assert_eq!(
        program.run(id("factorial"), &[5], &options).outcome(),
        Outcome::OutOfSteps
    );
}

/// `fn gcd(mut a: u64, mut b: u64) -> u64 { while b != 0 { (a, b) = (b, a % b); } a }`
#[test]
fn looping() {
    let mut f = Code::new("gcd", U64);
    let (a, b) = (f.parameter(U64), f.parameter(U64));
    f.begin(Scope::Block);
    f.begin(Scope::Loop);
    let is_done = f.bind(Ty::Bool, Rvalue::Binary(BinaryOp::Eq, U64, b, long(0)));
    f.begin(Scope::If(is_done));
    f.push(Statement::Exit(1));
    f.end();
    let remainder = f.binary(REM, a, b);
    f.set(a, Rvalue::Operand(b));
    f.set(b, Rvalue::Operand(remainder));
    f.push(Statement::Exit(0));
    f.push(Statement::Unreachable);
    f.end();
    f.end();
    f.returns(a);

    let run = link(vec![f]).run(id("gcd"), &[1071, 462], &Options::new());
    assert_eq!(run.outcome(), Outcome::Returned(21));
}

fn just(statement: Statement<'_>) -> Program {
    let mut f = Code::new("main", U64);
    f.variable(U64);
    f.push(statement);
    link(vec![f])
}

#[test]
#[unconfined]
fn malformed_functions_fault() {
    faults(&link(Vec::new()), Fault::UnknownItem(id("main")));
    faults(
        &just(Statement::Return(Operand::Copy(0))),
        Fault::UnassignedLocal(0),
    );
    faults(&just(Statement::Return(UNIT)), Fault::WrongResult);
    faults(
        &just(Statement::Assign(0, Rvalue::Operand(UNIT))),
        Fault::WrongType,
    );
    faults(&just(Statement::Exit(0)), Fault::InvalidExit);
    faults(&just(Statement::Label(0)), Fault::MissingReturn);
    faults(&just(Statement::Unreachable), Fault::Unreachable);
}

/// Calls `factorial` at these types, through a pointer that has been moved.
fn call_moved(offset: u64, parameter: Ty, result_type: Ty) -> Program {
    let mut f = Code::new("main", result_type);
    let pointer = f.function_pointer("factorial");
    let moved = f.map_address(pointer, BinaryOp::BitXor, offset);
    let n = f.call(
        result_type,
        FunctionRef::Indirect(moved),
        &[constant(parameter, 3)],
    );
    f.returns(n);
    link(vec![f, factorial()])
}

#[test]
#[unconfined]
fn indirect_calls() {
    gives(&call_moved(0, U64, U64), 6);
    faults(&call_moved(1, U64, U64), Fault::InvalidFunctionPointer);
    faults(&call_moved(0, U8, U64), Fault::WrongArguments);
    faults(&call_moved(0, U64, U8), Fault::WrongResult);
}

#[derive(Clone, Copy)]
enum Convention {
    Rattle,
    C,
}

/// Makes a pointer in one convention and uses it in another, to call or to make a second pointer.
fn through(made: Convention, used: Convention, is_copied: bool) -> Program {
    let mut f = Code::new("main", U64);
    let pointer = match made {
        Convention::Rattle => f.function_pointer("factorial"),
        Convention::C => f.bind(Ty::NonNull, Rvalue::CFunctionPointer(id("factorial"))),
    };
    let mut callee = match used {
        Convention::Rattle => FunctionRef::Indirect(pointer),
        Convention::C => FunctionRef::IndirectC(pointer),
    };
    if is_copied {
        callee = FunctionRef::Indirect(f.bind(Ty::NonNull, Rvalue::FunctionPointer(callee)));
    }

    let n = f.call(U64, callee, &[long(3)]);
    f.returns(n);
    link(vec![f, factorial()])
}

#[test]
#[unconfined]
fn conventions_do_not_mix() {
    gives(&through(Convention::C, Convention::C, false), 6);
    gives(&through(Convention::Rattle, Convention::Rattle, true), 6);
    faults(
        &through(Convention::C, Convention::Rattle, false),
        Fault::InvalidFunctionPointer,
    );
    faults(
        &through(Convention::Rattle, Convention::C, false),
        Fault::InvalidFunctionPointer,
    );
    faults(
        &through(Convention::C, Convention::C, true),
        Fault::InvalidFunctionPointer,
    );
}
