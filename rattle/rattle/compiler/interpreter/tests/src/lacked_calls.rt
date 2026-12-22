// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A system call that the interpreter doesn't simulate.

use crate::build::*;
use interpreter::{Fault, Options, Outcome};

#[unconfined]
fn outcome_of(name: &str) -> Vec<Outcome> {
    let mut f = Code::new("main", U64);
    f.system_call(name, &[]);
    f.returns(long(0));

    let mut options = Options::new();
    options.system_calls = vec![String::from("getpid"), String::from("read")];
    outcomes(&link(vec![f]), options, 1)
}

#[test]
#[unconfined]
fn an_allowed_call_is_no_fault() {
    assert_eq!(outcome_of("getpid"), [Outcome::LacksSystemCall]);
    assert_eq!(
        Outcome::LacksSystemCall.to_string(),
        "needs a system call that the interpreter doesn't have"
    );
}

#[test]
#[unconfined]
fn any_other_call_faults() {
    let faulted = Outcome::Faulted(Fault::InvalidSystemCall);
    assert_eq!(outcome_of("fork"), [faulted]);
    assert_eq!(outcome_of("read"), [faulted]);
}
