// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which thunks, descriptors and recipes a small program gets, and what happens without them.

use crate::LEVELS;
use crate::samples::Use::{Call, CallMethodOf, CallThroughPointer, PointTo};
use crate::samples::{FLOAT, Use, WIDE, WORD, empty_enum, id, impl_for, program, static_pointer};
use crate::steps::{Level, O3, defines, finish, pieces};
use base::ItemId;
use codegen::{BuildError, Unit};
use mir::Ty;
use object::Symbol;
use pool::Pool;

const FUNCTIONS: [(&str, Ty); 7] = [
    ("called", FLOAT),
    ("own_thunk", WORD),
    ("pointed", FLOAT),
    ("ignored", FLOAT),
    ("in_static", FLOAT),
    ("method", FLOAT),
    ("spare_method", FLOAT),
];

const WITH_RECIPES: [&str; 4] = ["Impl", "Type", "SpareImpl", "SpareType"];

const USES: [Use; 5] = [
    Call("called", FLOAT),
    Call("own_thunk", WORD),
    CallThroughPointer("pointed", FLOAT),
    PointTo("ignored"),
    CallMethodOf("Impl"),
];

const NEEDED: [&str; 6] = ["pointed", "ignored", "in_static", "method", "Impl", "Type"];

pub fn check(pool: &Pool) {
    let mut backend = O3(program_corpus::worker());
    for (name, level) in LEVELS {
        show_symbols(name, level, &mut backend, pool);
        for needed in NEEDED {
            show_without(name, needed, level, &mut backend, pool);
        }
        show_wide(name, level, &mut backend, pool);
    }
}

/// The usual program, but that nothing leads to `unused`.
fn sample(unused: &str) -> Unit {
    let mut uses = Vec::new();
    for it in USES {
        match it {
            CallThroughPointer(name, _) | PointTo(name) | CallMethodOf(name) if name == unused => {}
            _ => uses.push(it),
        }
    }

    let unless_unused = |name: &'static str, other: &'static str| if name == unused {
        other
    } else {
        name
    };
    let declarations = vec![
        empty_enum("Type"),
        empty_enum("SpareType"),
        impl_for(
            "Impl",
            unless_unused("Type", "SpareType"),
            unless_unused("method", "called")
        ),
        impl_for("SpareImpl", "SpareType", "spare_method"),
        static_pointer("STATIC", unless_unused("in_static", "called")),
    ];
    program(&uses, &FUNCTIONS, declarations)
}

fn show_symbols(name: &str, level: Level, backend: &mut O3, pool: &Pool) {
    let whole = sample("");
    let Ok(code) = pieces(&whole, &whole, level, backend, pool) else {
        return;
    };
    for (function, _) in FUNCTIONS {
        let thunk = defines(&code, Symbol::Thunk(id(function)));
        let descriptor = defines(&code, Symbol::Descriptors(id(function)));
        println!(
            "{} {}: thunk {}, descriptor {}",
            name, function, thunk, descriptor
        );
    }
    for item in WITH_RECIPES {
        let recipe = defines(&code, Symbol::Recipe(id(item)));
        println!("{} {}: recipe {}", name, item, recipe);
    }
    println!("{} sample: {}", name, outcome(finish(whole, code, pool)));
}

/// Builds with the extras of a program that doesn't need `needed`'s.
fn show_without(name: &str, needed: &str, level: Level, backend: &mut O3, pool: &Pool) {
    let whole = sample("");
    let Ok(code) = pieces(&whole, &sample(needed), level, backend, pool) else {
        return;
    };
    let found = outcome(finish(whole, code, pool));
    println!("{} without {}: {}", name, needed, found);
}

/// A parameter of 128 bits has a thunk like any other.
fn show_wide(name: &str, level: Level, backend: &mut O3, pool: &Pool) {
    let (call, functions) = (Call("wide", WIDE), [("wide", WIDE)]);
    let cases = [
        ("called", program(&[call], &functions, Vec::new())),
        (
            "pointed to",
            program(&[call, PointTo("wide")], &functions, Vec::new()),
        ),
        (
            "in a static",
            program(&[call], &functions, vec![static_pointer("STATIC", "wide")]),
        ),
    ];
    for (case, whole) in cases {
        let Ok(code) = pieces(&whole, &whole, level, backend, pool) else {
            return;
        };
        let thunk = defines(&code, Symbol::Thunk(id("wide")));
        let descriptor = defines(&code, Symbol::Descriptors(id("wide")));
        let found = outcome(finish(whole, code, pool));
        println!(
            "{} wide {}: thunk {}, descriptor {}, {}",
            name, case, thunk, descriptor, found
        );
    }
}

fn outcome(verdict: Result<(), BuildError>) -> String {
    match verdict {
        Ok(()) => String::from("built"),
        Err(BuildError::Link(link::Error::UnknownTarget(..))) => String::from("does not link"),
        Err(BuildError::Missing(item)) => format!("missing {}", name_of(item)),
        Err(BuildError::LeftOut(name)) => format!("missing {}", name.as_str()),
        Err(BuildError::Unproved(function)) => format!("unproved {}", function.as_str()),
        Err(other) => format!("{:?}", other),
    }
}

fn name_of(item: ItemId) -> &'static str {
    for name in NEEDED {
        if id(name) == item {
            return name;
        }
    }
    if id("wide") == item {
        "wide"
    } else {
        "another item"
    }
}
