// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which statics are writable.

use driver::Session;
use engine::Mode;
use files::Memory;
use limits::{CompilationConfig, EffortConfig};
use mir::Declaration;
use pool::Pool;

const ROOT: &str = "src/lib.rt";

const TYPES: &str = "
#[lang = \"unsafe_cell\"] pub struct UnsafeCell<T>(T);
pub struct Counter(UnsafeCell<u8>);
pub enum Maybe<T> { Empty, Full(T) }
";

/// The static's value is `Empty`, so only its type can tell.
fn is_writable(ty: &str) -> bool {
    let (mut files, pool) = (Memory::new(), Pool::new(1));
    let text = format!("{TYPES} pub static S: Maybe<{ty}> = Maybe::Empty;");
    files.insert(ROOT, text.as_bytes().to_vec());

    let (limits, effort) = (CompilationConfig::default(), EffortConfig::default());
    let mut session = Session::new(Mode::OneShot, "std", limits, effort, Vec::new(), &[]);
    session.load(&files, ROOT, &pool).expect("it loads");
    for batch in session.check(&pool).expect("it compiles") {
        for declaration in batch.declarations() {
            if let Declaration::Static(it) = &declaration.item().get() {
                return it.writable;
            }
        }
    }
    panic!("there is no static")
}

#[test]
fn plain_data_is_read_only() {
    for ty in ["u64", "[Maybe<u8>; 1000]", "&'static Counter"] {
        assert!(!is_writable(ty));
    }
}

#[test]
fn a_cell_or_a_very_long_array_is_writable() {
    for ty in ["Counter", "[Maybe<Counter>; 2]", "[u8; 2000000]"] {
        assert!(is_writable(ty));
    }
}
