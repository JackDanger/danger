// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt-core held to the elaborator: what it has built in, and files that the elaborator wrote. The tests that need no elaborator are in tests/core.

#[path = "../../src/built_in.rs"]
#[expect(dead_code)]
mod built_in;
#[path = "../common/mod.rs"]
mod common;
mod made;
mod written;

use antt_elab::session::{Cache, CheckOptions, LibraryChecked, check_project};
use antt_terms::globals::ItemRef;
use antt_terms::native::NativeRegistry;
use antt_terms::{Globals, StackBudget};
use antt_text::digest::Hashed;
use antt_text::session::item_name;
use common::*;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// The elaborator's check of the project at `dir`, with holes allowed and the extensions enabled.
fn check(dir: &Path, cache: Option<&str>, stack: StackBudget) -> LibraryChecked {
    let project = antt_elab::project::Project::read(&dir.join("antt-project.json"));
    let project = project.expect("a project");
    let mut opts = CheckOptions::on(stack);
    let natives = NativeRegistry::new(antt_native::ALL).select("nat,char,string");
    opts.natives = natives.expect("they are there");
    opts.allow_holes = true;
    opts.cache = cache.map(|dir| Cache {
        dir: dir.into(),
        threads: 0,
    });
    let checked = check_project(&project, &project.check_order(), opts);
    checked.unwrap_or_else(|_| panic!("no session")).session
}

/// The cache folder `into`, after a check of the project at `dir`.
fn filled(dir: PathBuf, into: String) -> String {
    antt_terms::with_large_stack(move |stack| {
        check(&dir, Some(&into), stack);
        into
    })
}

/// Each item's name, with hashes of its terms as trees.
fn hashes(g: &Globals) -> BTreeMap<&str, String> {
    let hash = |it| match it {
        ItemRef::Def(d) => format!("{:?}", (g.iface_hash(d), g.body_hash(d))),
        ItemRef::Data(x) => format!("{:?}", g.data_hash(x)),
        ItemRef::Record(r) => format!("{:?}", g.record_hash(r)),
    };
    BTreeMap::from_iter(
        g.item_refs()
            .map(|it| (&**item_name(g, it).expect("held"), hash(it))),
    )
}
