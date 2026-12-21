// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a crate takes in its one call of another crate's long function.

use crate::{body_of, call, define, id, mix, mixing};
use limits::CompilationConfig;
use mir::Operand::Copy;
use mir::{BodyBuf, Statement};
use mir_library::{Bodies, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

/// `main` takes this many steps before the call.
pub fn report(steps: u64, hint: Hint) {
    let mut main = BodyBuf::new();
    mix(&mut main, steps);
    call(&mut main, 0, 1, &[Copy(0)]);
    main.push(&Statement::Return(Copy(0)));
    let mut callee = define(1, 1, &mixing(0, 150));
    callee.source = callee.source.map(|it| Source::new(it.function, hint));
    let crates = [
        Bodies::new(vec![define(0, 1, &main)], Vec::new(), Vec::new()),
        Bodies::new(vec![callee], Vec::new(), Vec::new()),
    ];
    let library = Library::new(&crates, CompilationConfig::default());
    let budget = Budget::large();
    let optimized = optimize(id(0), &crates[0], &library, budget, &Pool::new(1));
    let mut body = body_of(&optimized.functions()[0]);
    let calls = body.any(|it| matches!(it, Statement::Call(..)));
    let marked = hint.is_inline;
    println!("{steps} steps before a call of another crate, marked {marked}: calls {calls}");
}
