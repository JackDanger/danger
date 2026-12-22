// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles `sample`, whose `main` reaches a deep tree of instances. Idle threads share those, and
//! the output mustn't show which thread compiled what.

mod imports;
mod proved;

use codegen::Unit;
use driver::Session;
use engine::Mode;
use files::Disk;
use limits::{CompilationConfig, EffortConfig};
use mir_library::{Bodies, Visible};
use objects::{DEFAULT_FUEL, Policy};
use pool::Pool;
use resolve::Interface;
use std::sync::Arc;

const CORE: &str = "../../../../../../library/core/src/lib.rt";

const RUNS: usize = 10;

fn main() {
    let alone = Pool::new(1);
    let mut core = open("core", CORE, Vec::new(), &[], &alone);
    let interface = core.interface(&alone).ok().expect("core compiles");
    let layouts = core.codegen_interface(&alone).ok().expect("core compiles");
    let whole = bodies_of(&mut core, &alone);
    let below = [whole.export(Visible::Generic)];
    let mut app = open("app", "sample/main.rt", vec![interface], &[layouts.clone()], &alone);
    let own = bodies_of(&mut app, &alone);

    // With less fuel, some copies call shared code or are private.
    let pools = [Pool::new(2), Pool::new(3), Pool::new(8), Pool::new(32)];
    for fuel in [DEFAULT_FUEL * 16, DEFAULT_FUEL, 300, 100, 40] {
        let (count, first) = object_of(&own, &below, fuel, &alone);
        let is_same = |pool: &Pool| object_of(&own, &below, fuel, pool).1 == first;
        println!(
            "fuel {}: many copies {}, the same on any number of threads {}",
            fuel,
            count > 100,
            pools.iter().all(|pool| (0..RUNS).all(|_| is_same(pool)))
        );
        proved::report(&[&own, &whole], fuel, &alone, &pools);
    }
    imports::report(&mut core, &layouts, &whole, &alone, &pools);
}

fn open(
    name: &str,
    root: &str,
    interfaces: Vec<Interface>,
    layouts: &[Arc<Unit>],
    pool: &Pool,
) -> Session {
    let mut session = unloaded(name, interfaces, layouts);
    session.load(&Disk, root, pool).ok().expect("a source file");
    session
}

fn unloaded(name: &str, interfaces: Vec<Interface>, layouts: &[Arc<Unit>]) -> Session {
    Session::new(
        Mode::OneShot,
        name,
        CompilationConfig::default(),
        EffortConfig::default(),
        interfaces,
        layouts,
    )
}

fn bodies_of(session: &mut Session, pool: &Pool) -> Bodies {
    session.bodies(pool).ok().expect("the crate compiles")
}

/// How many definitions it has, and its bytes.
fn object_of(own: &Bodies, below: &[Bodies], fuel: u32, pool: &Pool) -> (usize, Vec<u8>) {
    let (policy, limits) = (Policy::with_exposed(fuel), CompilationConfig::default());
    let compiled = objects::specialize("app", own, below, policy, limits, pool).expect("an object");
    let batches = compiled.object.batches();
    let count = batches.iter().map(|it| it.definitions().len()).sum();
    let chunks = compiled
        .object
        .to_chunks(pool)
        .ok()
        .expect("a small object");
    (count, chunks.concat())
}
