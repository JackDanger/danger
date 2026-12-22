// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small programs of three crates, whose `main` returns 0 unless a part is changed.

use crate::writing::{Sum, bytes, dyn_caller, id, impl_with, leaf, pointer_to, thread_local};
use base::ItemId;
use codegen::{Named, Unit};
use limits::CompilationConfig;
use specializer::{DEFAULT_FUEL, Hint, Library, Policy, Session};
use specializer_programs::Program;
use specializing::shelf_of;

/// What may change between two steps of a build.
#[derive(Clone, Copy)]
pub struct Numbers {
    pub in_generic: u64,
    pub in_inlined: u64,
    pub in_plain: u64,
    pub size: usize,
}

pub const USUAL: Numbers = Numbers {
    in_generic: 1,
    in_inlined: 2,
    in_plain: 3,
    size: 4,
};

pub fn all() -> Vec<Program> {
    vec![layers(USUAL), unreached(), pointers()]
}

/// `main` calls `middle`, which calls all of the lowest crate's functions.
pub fn layers(numbers: Numbers) -> Program {
    let mut main = Sum::new(0, 256 - 10);
    main.add_call("middle", &[]);
    program("layers", main, numbers)
}

/// `middle` is compiled, though `main` doesn't reach it. So what it calls has to be defined.
fn unreached() -> Program {
    program("unreached", Sum::new(0, 0), USUAL)
}

/// Pointers and methods lead to functions of other crates, above and below.
fn pointers() -> Program {
    let mut main = Sum::new(0, 256 - 19);
    let own = main.witness("Own");
    main.add_call("by_witness", &[own]);
    main.add_call("middle", &[]);

    let mut middle = Sum::new(0, 0);
    let lower = middle.witness("Lower");
    middle.add_call("by_witness", &[lower]);
    middle.add_call_by_pointer("four");
    middle.add_call_by_static("EIGHT");

    let mut by_witness = Sum::new(1, 0);
    by_witness.add_method_call(0);
    let lowest = vec![
        by_witness.finish("by_witness"),
        leaf("two", 2),
        leaf("four", 4),
        leaf("eight", 8),
    ];
    let declarations = vec![impl_with("Lower", "two"), pointer_to("EIGHT", "eight")];
    Program {
        name: String::from("pointers"),
        units: vec![
            Unit::new(
                vec![main.finish("main"), leaf("one", 1)],
                vec![impl_with("Own", "one")],
            ),
            Unit::new(vec![middle.finish("middle")], Vec::new()),
            Unit::new(lowest, declarations),
        ],
        hints: vec![(id("two"), Hint::Never), (id("four"), Hint::Inline)],
        main: id("main"),
    }
}

/// `eight` is only called through a pointer, so by its thunk.
pub fn thunk() -> Program {
    let mut main = Sum::new(0, 256 - 9);
    main.add_call_by_static("EIGHT");
    Program {
        name: String::from("thunk"),
        units: vec![
            Unit::new(vec![main.finish("main")], Vec::new()),
            Unit::new(vec![leaf("eight", 8)], vec![pointer_to("EIGHT", "eight")]),
        ],
        hints: Vec::new(),
        main: id("main"),
    }
}

/// `by_dyn` calls a method of a `dyn`.
pub fn dyn_call() -> Program {
    let mut main = Sum::new(0, 256 - 9);
    let own = main.witness("Own");
    main.add_call_with_table("by_dyn", own);
    Program {
        name: String::from("dyn"),
        units: vec![
            Unit::new(
                vec![main.finish("main"), leaf("eight", 8)],
                vec![impl_with("Own", "eight")],
            ),
            Unit::new(vec![dyn_caller("by_dyn")], Vec::new()),
        ],
        hints: vec![(id("by_dyn"), Hint::Never)],
        main: id("main"),
    }
}

/// `None` if the function isn't written at all.
pub fn has_summary(program: &Program, name: &str) -> Option<bool> {
    let shelf = shelf_of(&program.units, &program.hints);
    let library = Library::new(&shelf, Vec::new(), CompilationConfig::default());
    let mut session = Session::new(id("summaries"), &library, Policy::new(DEFAULT_FUEL));
    let mut written = session.function(id(name)).ok()?;
    Some(written.summary().is_some())
}

pub fn with_thread_local() -> Program {
    let mut program = layers(USUAL);
    let unused = Unit::new(Vec::new(), vec![thread_local("UNUSED")]);
    program.units.push(unused);
    program
}

/// A function has the id that the instance of `generic` gets in a build of the whole program.
pub fn clash() -> Program {
    let mut program = layers(USUAL);
    let spare = Sum::new(0, 0).finish("spare");
    let named = Named::new(
        instance_in(&program),
        spare.name().clone(),
        spare.item().clone(),
    );
    program.units.push(Unit::new(vec![named], Vec::new()));
    program
}

fn instance_in(program: &Program) -> ItemId {
    let shelf = shelf_of(&program.units, &program.hints);
    let library = Library::new(&shelf, Vec::new(), CompilationConfig::default());
    let (scope, policy) = (id("the whole program"), Policy::new(DEFAULT_FUEL));
    let mut session = Session::new(scope, &library, policy);
    let written = session.function(id("middle")).ok();
    written.expect("it calls a generic function").pack();
    session.next_instance().expect("it is owed").id
}

fn program(name: &str, main: Sum, numbers: Numbers) -> Program {
    let mut middle = Sum::new(0, 0);
    let ty = middle.named("Bytes");
    middle.add_call("generic", &[ty]);
    middle.add_call("inlined", &[]);
    middle.add_call("plain", &[]);

    let mut generic = Sum::new(1, numbers.in_generic);
    generic.add_size(0);
    let lowest = vec![
        generic.finish("generic"),
        Sum::new(0, numbers.in_inlined).finish("inlined"),
        Sum::new(0, numbers.in_plain).finish("plain"),
    ];
    Program {
        name: String::from(name),
        units: vec![
            Unit::new(vec![main.finish("main")], Vec::new()),
            Unit::new(vec![middle.finish("middle")], Vec::new()),
            Unit::new(lowest, vec![bytes("Bytes", numbers.size)]),
        ],
        hints: vec![
            (id("middle"), Hint::Never),
            (id("generic"), Hint::Never),
            (id("inlined"), Hint::Inline),
            (id("plain"), Hint::Never),
        ],
        main: id("main"),
    }
}
