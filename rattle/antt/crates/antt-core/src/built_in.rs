// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What this program has from the elaborator's side, as text: `Prim`, the extensions' modules, and the format of checked files. tests/with_elab holds each to its source.

use antt_terms::Globals;
use antt_terms::globals::DataName;
use antt_terms::native::ExtensionRef;
use antt_text::{FrontError, Pool, Schedule, Session};

/// `artifact::FORMAT` of antt-elab.
pub const FORMAT: u32 = 98;

/// The kinds of line in a checked file's head.
pub const LINE_KEYS: &str = "antt-checked seal kernel module library source part content exports shows import saw stands written passes applies covers reaches unowned over-parts \
    imports-written not-had asked declarations limits natives walked paths unused warnings tactics handles holes axioms rests-on skipped refused notes reads items directory head interface digest body";

pub const PRIM: &str = include_str!("../built-in/prim.core.antt");

/// The module of each extension that has literals, with its child modules, but for what antt-native has as core text.
pub const MODULES: [(&str, &str); 3] = [
    ("nat", include_str!("../built-in/nat.core.antt")),
    ("char", include_str!("../built-in/char.core.antt")),
    ("string", include_str!("../built-in/string.core.antt")),
];

/// The line in such a text at which antt-native's core texts go in. With no such line they follow the text.
pub const SHIPPED: &str =
    "-- Here antt-native's core texts are read. Last, what the elaborator derives for them.\n";

/// The core texts of the extension's modules, in their order.
pub fn texts_of(ext: ExtensionRef) -> impl Iterator<Item = &'static str> {
    let made = MODULES.iter().find(|it| it.0 == ext.name());
    let made = made.expect("it is built in").1;
    let (first, last) = made.split_once(SHIPPED).unwrap_or((made, ""));
    let shipped = (ext.children().iter()).filter(|it| it.name.ends_with(".core"));
    ([first].into_iter().chain(shipped.map(|it| it.source))).chain([last])
}

pub enum Step {
    /// The session is to take its items.
    Text(&'static str),
    /// The session has bound the extension's literals, or its operation of that number, to the item of this name.
    Bound(&'static str, Option<usize>, &'static str),
}

/// `Prim` and the enabled extensions' modules, and each extension bound to its module. Native code then computes in place of some of these
/// definitions, and `--allow-axioms` names their axioms, so no input may declare a name under `Prim`.
pub fn steps<E>(
    g: &mut Globals,
    mut take: impl FnMut(&mut Globals, Step) -> Result<(), E>,
) -> Result<(), E> {
    take(g, Step::Text(PRIM))?;
    for (ix, ext) in g.natives().iter() {
        let Some(scalar) = ext.scalar() else {
            continue;
        };
        texts_of(ext).try_for_each(|text| take(g, Step::Text(text)))?;
        let Some(DataName::Sort(sort)) = g.lookup_data(scalar.sort()) else {
            panic!("no data type {}", scalar.sort());
        };
        assert!(g.bind_native_literals(ix, sort).is_ok());
        take(g, Step::Bound(ext.name(), None, scalar.sort()))?;
        for (k, op) in scalar.ops().iter().enumerate() {
            let def = g.lookup(op).expect("it is defined");
            assert!(g.bind_native_op(ix, k, def).is_ok());
            take(g, Step::Bound(ext.name(), Some(k), op))?;
        }
    }
    Ok(())
}

/// Has the kernel behind the session check them.
pub fn load(g: &mut Globals, pool: &Pool) -> Result<(), FrontError> {
    steps(g, |g, step| match step {
        Step::Text(it) => (Session::on_globals(g).load_on(it, pool, Schedule::Fifo)).map(drop),
        Step::Bound(..) => Ok(()),
    })
}
