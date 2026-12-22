// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An object that fails because of its copies is made again with none.

use codegen::Unit;
use driver::Session;
use engine::Mode;
use files::Disk;
use limits::{CompilationConfig, EffortConfig};
use mir_library::Visible;
use objects::{DEFAULT_FUEL, Policy};
use pool::Pool;
use resolve::Interface;
use std::sync::Arc;

const CORE: &str = "../../../../../../library/core/src/lib.rt";

fn main() {
    let pool = Pool::new(1);
    let mut core = open("core", CORE, Vec::new(), &[], &pool);
    let interface = core.interface(&pool).ok().expect("core compiles");
    let layouts = core.codegen_interface(&pool).ok().expect("core compiles");
    let whole = core.bodies(&pool).ok().expect("core compiles");
    let below = [whole.export(Visible::Generic)];

    for sample in ["sample/main.rt", "large/main.rt"] {
        let (interfaces, layouts) = (vec![interface.clone()], [layouts.clone()]);
        let mut app = open("app", sample, interfaces, &layouts, &pool);
        let own = app.bodies(&pool).ok().expect("the sample compiles");

        let policy = Policy::with_exposed(DEFAULT_FUEL);
        let limits = CompilationConfig::default();
        let compiled = objects::specialize("app", &own, &below, policy, limits, &pool);
        println!("{sample}: made {}", compiled.is_ok());
    }
}

fn open(
    name: &str,
    root: &str,
    interfaces: Vec<Interface>,
    layouts: &[Arc<Unit>],
    pool: &Pool,
) -> Session {
    let mut session = Session::new(
        Mode::OneShot,
        name,
        CompilationConfig::default(),
        EffortConfig::default(),
        interfaces,
        layouts,
    );
    session.load(&Disk, root, pool).ok().expect("a source file");
    session
}
