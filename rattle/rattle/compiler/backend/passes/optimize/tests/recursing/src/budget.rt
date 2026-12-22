// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function that may come back to itself through a pointer keeps its frame small.

use crate::{BYTE, call, call_first_of, calls, define, long_table, named, other, small, table};
use base::ItemId;
use limits::CompilationConfig;
use mir::Operand::Copy;
use mir::{BodyBuf, List, Statement, Term, TermBuf, Ty};
use mir_library::{Bodies, Defined, Hint, Library};
use mir_optimizer::{Budget, rewrite};
use pool::Pool;

pub fn report(is_pointed_to: bool) {
    let mut body = BodyBuf::new();
    call(&mut body, "roomy");
    call(&mut body, "tight");
    call_first_of(&mut body, "table");
    body.push(&Statement::Return(Copy(0)));
    // The tables lead to `caller`.
    let name = if is_pointed_to { "caller" } else { "apart" };
    let mut functions = vec![define(name, &TermBuf::new(), &body, Hint::NEVER)];
    functions.extend([lends("roomy", 128), lends("tight", 64), small(), other()]);
    if !is_pointed_to {
        functions.push(lends("caller", 8));
    }

    let crates = [Bodies::new(functions, vec![table(), long_table()], Vec::new())];
    let library = Library::new(&crates, CompilationConfig::default());
    let (id, pool, lent) = (ItemId::root("program"), Pool::new(1), library.lend());
    let whole = Budget {
        sees_all_calls: true,
        ..Budget::large()
    };
    let result = rewrite(id, &crates[0], lent, lent, whole, &pool);
    for it in result.changed() {
        if it.name().as_str() == name {
            let (roomy, tight) = (calls(it.item(), "roomy"), calls(it.item(), "tight"));
            println!("pointed to {is_pointed_to}: calls 128 bytes {roomy}, 64 bytes {tight}");
        }
    }
}

/// It lends its storage to `other`.
fn lends(name: &str, bytes: u64) -> Defined {
    let (mut terms, mut inner, mut body) = (TermBuf::new(), BodyBuf::new(), BodyBuf::new());
    let buffer = Ty::Term(terms.push(&Term::FixedArray(BYTE, bytes)));
    inner.push(&Statement::Call(0, named("other"), List::new(&[Copy(1)])));
    body.push(&Statement::WithStorage(1, buffer, inner.as_body()));
    body.push(&Statement::Return(Copy(0)));
    define(name, &terms, &body, Hint::UNMARKED)
}
