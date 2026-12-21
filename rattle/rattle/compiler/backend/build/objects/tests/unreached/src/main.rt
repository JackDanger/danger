// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An object of what `main` reaches has all that its code, tables and statics lead to, and what other
//! objects import. Only the backend's refusals of the rest are left out with it. What a `Config` asks
//! for, as a verdict does, leaves nothing out.

use backend::Config;
use base::ItemId;
use codegen::{BuildError, Unit};
use driver::Session;
use engine::Mode;
use files::Disk;
use limits::{CompilationConfig, EffortConfig};
use mir_library::{Bodies, Visible};
use object::Object;
use objects::{Afterward, DEFAULT_FUEL, Policy};
use pool::Pool;
use resolve::Interface;
use std::collections::HashSet;
use std::sync::Arc;

const CORE: &str = "../../../../../../library/core/src/lib.rt";

const NAMES: [&str; 9] = [
    "by_method",
    "by_static",
    "by_unnamed_static",
    "by_pointer",
    "by_instance",
    "by_import",
    "by_imported_code",
    "unused",
    "by_unused_code",
];

fn main() {
    let (alone, several) = (Pool::new(1), Pool::new(4));
    let mut core = open("core", CORE, Vec::new(), &[], &alone);
    let interface = core.interface(&alone).ok().expect("core compiles");
    let layouts = core.codegen_interface(&alone).ok().expect("core compiles");
    let whole = core.bodies(&alone).ok().expect("core compiles");
    let below = [whole.export(Visible::Generic)];
    let bodies_of = |sample: &str| {
        let root = format!("{sample}/main.rt");
        let (names, layouts) = (vec![interface.clone()], [layouts.clone()]);
        open("app", &root, names, &layouts, &alone)
            .bodies(&alone)
            .ok()
    };

    let own = [bodies_of("kept").expect("the sample compiles")];
    for pool in [&alone, &several] {
        let object = compile(&own, &below, "by_import", pool)
            .ok()
            .expect("an object");
        let kept: Vec<&str> = NAMES.into_iter().filter(|it| has(&object, it)).collect();
        println!("kept: {}, links {}", kept.join(" "), links(&whole, object, pool));
    }

    let own = [bodies_of("huge").expect("the sample compiles")];
    for imported in ["main", "unused"] {
        let is_refused = compile(&own, &below, imported, &alone).is_err();
        println!("huge, where {imported} is needed: refused {is_refused}");
    }

    println!("constant: refused {}", bodies_of("constant").is_none());

    let [export] = below;
    let crates = [bodies_of("kept").expect("the sample compiles"), export];
    let (config, limits) = (Config::dev(DEFAULT_FUEL), CompilationConfig::default());
    let all = objects::compile("app", &crates, config, limits, &mut Vec::new(), &alone);
    let object = all.ok().expect("an object").object;
    println!("by a config: unused code kept {}", has(&object, "by_unused_code"));
}

fn compile(
    own: &[Bodies],
    below: &[Bodies],
    imported: &str,
    pool: &Pool,
) -> Result<Object, BuildError> {
    let mut ids = HashSet::new();
    ids.insert(ItemId::root("app").child(imported));
    let compiled = objects::compile_reached(
        "app",
        ids,
        own,
        below,
        Policy::with_exposed(DEFAULT_FUEL),
        CompilationConfig::default(),
        Afterward::GoesOn,
        pool,
    )?;
    Ok(compiled.object)
}

fn has(object: &Object, name: &str) -> bool {
    let whole = format!("app::{name}");
    let mut all = object.batches().iter().flat_map(|it| it.definitions());
    all.any(|it| it.declaration().name().as_str() == whole)
}

fn links(core: &Bodies, app: Object, pool: &Pool) -> bool {
    let (policy, limits) = (Policy::with_exposed(0), CompilationConfig::default());
    let core = objects::specialize("core", core, &[], policy, limits, pool).expect("an object");
    let config = codegen::runtime_config();
    codegen::link_program(vec![core.object, app], "app", limits, config, pool).is_ok()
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
