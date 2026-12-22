// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Name};
use codegen::{BuildError, link_hosted, runtime_config};
use limits::CompilationConfig;
use object::{Contents, Data, Declaration, Definition, Object, Pointer, Symbol};
use pool::Pool;

/// A static that holds a `dyn` points to the slot for its table.
fn static_with_dyn(name: &str) -> Object {
    let id = ItemId::root(name);
    let declared = Declaration::new(Symbol::Static(id), Name::new(name), Vec::new());
    let slot = Pointer::new(0, Symbol::Shortcut(id), 0);
    let contents = Contents::Variable(Data::new(vec![0; 8], vec![slot], 8));
    Object::new(vec![Definition::new(declared, contents)], Vec::new())
}

#[test]
fn a_library_has_no_main_to_fill_its_statics() {
    let limits = CompilationConfig::default();
    let objects = vec![static_with_dyn("SHAPE")];
    let linked = link_hosted(objects, None, limits, runtime_config(), 0, &Pool::new(1));

    assert!(matches!(&linked, Err(BuildError::TableInStatic(name)) if name.as_str() == "SHAPE"));
}
