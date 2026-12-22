// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! IO, `await`, starred clauses and statements by hand, two or more in a function.

pub mod printing;
pub mod waiting;

pub trait Counter {
    fn bump(&mut self);
}

/// Each `make` gives a ticket, which `spend` takes.
#[total]
fn make()
    ensures* { specs.ticket }
{}

#[total]
fn spend()
    requires* { specs.ticket }
{}

pub fn bump_between(counter: &mut &mut dyn Counter) {
    make();
    counter.bump();
    spend();
}

pub fn copy_between(flag: bool) {
    make();
    let mut kept = false;
    if flag {
        'copy: {
            kept = flag;
        }
    }
    spend();
}
