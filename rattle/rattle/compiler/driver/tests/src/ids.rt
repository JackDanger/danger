// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A module that is never declared mustn't be taken for another with its id.

use driver::Session;
use engine::Mode;
use files::Memory;
use limits::{CompilationConfig, EffortConfig};

/// Only plain Rattle refuses this for its private type.
const PLAIN: &str = "pub mod plain { struct Private; pub fn make() -> Private { Private } }";

fn errors(root: &str, mut files: Memory) -> String {
    files.insert("src/lib.rt", root.as_bytes().to_vec());
    let (limits, effort) = (CompilationConfig::default(), EffortConfig::default());
    let mut session = Session::new(Mode::OneShot, "app", limits, effort, Vec::new(), &[]);
    crate::edits::build(&mut session, &files).expect_err("it is refused")
}

fn errors_beside_left_out(name: &str) -> String {
    let mut files = Memory::new();
    files.insert(&format!("src/{name}.rs"), b"#![cfg(any())]".to_vec());
    errors(&format!("mod {name}; {PLAIN}"), files)
}

#[test]
fn a_module_with_the_path_of_a_left_out_file_keeps_its_dialect() {
    assert_eq!(errors_beside_left_out("plain"), errors_beside_left_out("other"));
}

#[test]
fn a_module_with_only_its_id_is_refused() {
    assert!(errors_beside_left_out("zDGFKAAT9VuVBWu").contains("IdCollision"));
}

/// The other function's second block has the id of that of `main`.
#[test]
fn a_block_with_only_a_malformed_item_has_its_own_id() {
    let other = "fn zFFJCKAxGy3bOfu() { { fn unused() {} } { fn helper() {} } }";
    let root = format!("{other} fn main() {{ unsafe move; helper() }}");
    assert!(errors(&root, Memory::new()).contains("IdCollision"));
}
