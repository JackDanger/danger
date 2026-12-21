// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives two items one id.

use crate::{compile, exports_of, stored, top};
use base::{ItemId, Name};
use codegen::BuildError;
use mir_library::{Bodies, Declared, Defined, LoadError, load_reached};
use pool::Pool;
use whole_programs::Program;

pub fn report(program: &Program, pool: &Pool) {
    let nowhere = ItemId::root("nowhere");
    let (own, mut exports) = (top(program), exports_of(program));
    let reached = load_reached(&own, &stored(&exports)).expect("sound files");
    let function = reached.functions().first().expect("a function");
    let declared = reached.declarations().first().expect("a declaration");

    // Nothing mentions `main`, or a foreign function that isn't called.
    let (outside, name) = (object::foreign_id("outside"), Name::new("outside"));
    for id in [program.main, outside] {
        exports.push(declaring(id, declared, vec![name.clone()]));
        let seen = load_reached(&own, &stored(&exports)).expect("sound files");
        println!(
            "  fuel sees the clash: {}",
            matches!(compile(program, &[seen], pool), Err(BuildError::SameId(it)) if it == id)
        );
        exports.pop();
    }

    exports.push(declaring(nowhere, declared, vec![name.clone()]));
    let seen = load_reached(&own, &stored(&exports)).expect("sound files");
    println!(
        "  foreign functions are kept: {}",
        seen.foreign().last() == Some(&name)
    );

    for other in [
        defining(nowhere, function),
        declaring(nowhere, declared, Vec::new()),
    ] {
        exports.push(other);
        let outcome = load_reached(&own, &stored(&exports));
        println!(
            "  an unreached clash is refused: {}",
            matches!(outcome, Err(LoadError::SameId(id)) if id == nowhere)
        );
        exports.pop();
    }
}

fn defining(id: ItemId, function: &Defined) -> Bodies {
    let mut function = function.clone();
    function.id = id;
    Bodies::new(vec![function], Vec::new(), Vec::new())
}

fn declaring(id: ItemId, declared: &Declared, foreign: Vec<Name>) -> Bodies {
    let mut declared = declared.clone();
    declared.id = id;
    Bodies::with_foreign(Vec::new(), vec![declared], Vec::new(), foreign)
}
