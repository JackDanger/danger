// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function has a thunk, a recipe and a descriptor if its object points to it, or if a crate below
//! declares it, whose object may. The executables go in the folder that the argument names.

use codegen::{Unit, link_program, runtime_config};
use driver::Session;
use engine::Mode;
use files::Disk;
use limits::{CompilationConfig, EffortConfig};
use mir_library::{Bodies, Visible};
use object::{Object, Symbol};
use objects::{Afterward, DEFAULT_FUEL, Policy};
use pool::Pool;
use resolve::Interface;
use std::collections::HashSet;
use std::sync::Arc;

const CORE: &str = "../../../../../../library/core/src/lib.rt";

const FUNCTIONS: [&str; 4] = [
    "app::only_called",
    "app::pointed_to",
    "meter::extern-scale",
    "meter::extern-offset",
];

fn main() {
    let Some(folder) = std::env::args().nth(1) else {
        return;
    };
    let (alone, several) = (Pool::new(1), Pool::new(4));
    let (policy, limits) = (
        Policy::with_exposed(DEFAULT_FUEL),
        CompilationConfig::default(),
    );
    let mut core = open("core", CORE, &mut [], &alone);
    let mut meter = open("meter", "meter/lib.rt", &mut [&mut core], &alone);
    let mut app = open("app", "app/main.rt", &mut [&mut core, &mut meter], &alone);
    let (core, meter) = (bodies_of(&mut core, &alone), bodies_of(&mut meter, &alone));
    let own = [bodies_of(&mut app, &alone)];
    let below = [
        core.export(Visible::Generic),
        meter.export(Visible::Generic),
    ];

    for (name, is_reached, pool) in [
        ("whole", false, &alone),
        ("reached", true, &alone),
        ("reached_by_threads", true, &several),
    ] {
        let compiled = if is_reached {
            let (imported, afterward) = (HashSet::new(), Afterward::GoesOn);
            objects::compile_reached(
                "app", imported, &own, &below, policy, limits, afterward, pool,
            )
        } else {
            objects::specialize_program("app", &own, &below, policy, limits, pool)
        };
        let top = compiled.expect("an object").object;
        for function in FUNCTIONS {
            println!("{name}, {function}: {}", symbols_of(&top, function).join(" "));
        }

        let built = |name: &str, own: &Bodies, policy: Policy, below: &[Bodies]| {
            let compiled = objects::specialize(name, own, below, policy, limits, pool);
            compiled.expect("an object").object
        };
        let all = vec![
            built("core", &core, Policy::new(0), &[]),
            built("meter", &meter, policy, &below[..1]),
            top,
        ];
        let file = link_program(all, "app", limits, runtime_config(), pool).expect("it links");
        let is_written = std::fs::write(&format!("{folder}/{name}"), &file.to_vec()).is_ok();
        println!("{name}: {is_written}");
    }
}

fn symbols_of(object: &Object, function: &str) -> Vec<&'static str> {
    let mut kinds = Vec::new();
    for it in object.batches().iter().flat_map(|it| it.definitions()) {
        if it.declaration().name().as_str() == function {
            kinds.push(match it.symbol() {
                Symbol::Function(_) => "code",
                Symbol::Thunk(_) => "thunk",
                Symbol::Recipe(_) => "recipe",
                Symbol::Descriptors(_) => "descriptor",
                _ => "other",
            });
        }
    }
    kinds.sort();
    kinds
}

fn open(name: &str, root: &str, below: &mut [&mut Session], pool: &Pool) -> Session {
    let (mut interfaces, mut layouts): (Vec<Interface>, Vec<Arc<Unit>>) = (Vec::new(), Vec::new());
    for it in below {
        interfaces.push(it.interface(pool).ok().expect("the crate compiles"));
        layouts.push(it.codegen_interface(pool).ok().expect("the crate compiles"));
    }
    let mut session = Session::new(
        Mode::OneShot,
        name,
        CompilationConfig::default(),
        EffortConfig::default(),
        interfaces,
        &layouts,
    );
    session.load(&Disk, root, pool).ok().expect("a source file");
    session
}

fn bodies_of(session: &mut Session, pool: &Pool) -> Bodies {
    session.bodies(pool).ok().expect("the crate compiles")
}
