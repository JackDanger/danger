// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading, writing and exiting.

use crate::build::*;
use interpreter::{Fault, Options, Outcome, Program};
use mir::{Statement, Ty};

// An error is its number, negated.
const EINTR: u128 = (1 << 64) - 4;

const EBADF: u128 = (1 << 64) - 9;

/// Reads once into four bytes, writes them out, writes the first as an error and reports it, and
/// exits with status 3.
fn echo() -> Program {
    let mut f = Code::new("main", U64);
    let buffer = f.storage(U32);
    let count = f.system_call("read", &[long(0), buffer, long(4)]);
    f.system_call("write", &[long(1), buffer, count]);
    f.system_call("write", &[long(2), buffer, long(1)]);
    f.system_call("report", &[buffer, long(1)]);
    f.system_call("exit_group", &[long(3)]);
    f.push(Statement::Unreachable);
    link(vec![f])
}

fn with_input() -> Options {
    let mut options = Options::new();
    options.stdin = b"hello".to_vec();
    options
}

#[unconfined]
#[test]
fn it_echoes_and_exits() {
    let run = echo().run(id("main"), &[], &with_input());
    assert_eq!(run.outcome(), Outcome::Exited(3));
    assert_eq!(run.stdout(), b"hell");
    assert_eq!(run.stderr(), b"hh");
}

/// Returns what the call answers, for a buffer of two bytes.
fn answer(name: &str, file: u64) -> Program {
    let mut f = Code::new("main", Ty::Isize);
    let buffer = f.storage(U16);
    let count = f.system_call(name, &[long(file), buffer, long(2)]);
    f.returns(count);
    link(vec![f])
}

#[unconfined]
fn may_fall_short(program: &Program) {
    assert_eq!(outcomes(program, with_input(), 200), [Outcome::Returned(2)]);

    let mut options = with_input();
    options.is_unreliable = true;
    let found = outcomes(program, options, 200);
    assert_eq!(found.len(), 3);
    assert!(found.contains(&Outcome::Returned(1)) && found.contains(&Outcome::Returned(EINTR)));
}

#[test]
#[unconfined]
fn only_an_unreliable_platform_falls_short() {
    may_fall_short(&answer("read", 0));
    may_fall_short(&answer("write", 1));
}

#[test]
#[unconfined]
fn there_are_only_the_standard_streams() {
    gives(&answer("read", 1), EBADF);
    gives(&answer("write", 3), EBADF);
}

fn on_a_byte(name: &str, size: u64) -> Program {
    let mut f = Code::new("main", U64);
    let buffer = f.storage(U8);
    f.system_call(name, &[long(1), buffer, long(size)]);
    f.returns(long(0));
    link(vec![f])
}

#[test]
#[unconfined]
fn uninitialized_bytes_can_be_written() {
    gives(&on_a_byte("write", 1), 0);
}

#[test]
#[unconfined]
fn misuse_faults() {
    faults(&on_a_byte("read", 2), Fault::OutOfBounds);
    faults(&on_a_byte("fork", 1), Fault::InvalidSystemCall);
}
